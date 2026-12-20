//! Blean reader. Rare metadata and declaration records are rendered as NDJSON to share its validation.

use super::Mapped;
use super::importer::{BYTES_PER_LINE, Importer};
use crate::checker::bytes;
use crate::error::{ExportError, Result, invalid};
use crate::term::arena::Arena;
use crate::term::intern::Store;
use olean_export::record::{Decl, IndFlags};
use olean_export::{Counts, Record, Sink, blean, ndjson::Ndjson};
use serde_json::Value;
use std::fmt::Display;
use std::fs::File;
use std::io::{self, Read, Seek};

pub use olean_export::blean::{MAGIC, MAGIC_V2, sniff};

/// `Record` variant indices, which postcard writes as the tag.
mod tag {
    pub const META: u32 = 0;
    pub const NAME_STR: u32 = 1;
    pub const NAME_NUM: u32 = 2;
    pub const SUCC: u32 = 3;
    pub const MAX: u32 = 4;
    pub const IMAX: u32 = 5;
    pub const PARAM: u32 = 6;
    pub const BVAR: u32 = 7;
    pub const SORT: u32 = 8;
    pub const CONST: u32 = 9;
    pub const APP: u32 = 10;
    pub const LAM: u32 = 11;
    pub const PI: u32 = 12;
    pub const LET: u32 = 13;
    pub const NAT: u32 = 14;
    pub const STR: u32 = 15;
    pub const PROJ: u32 = 16;
    pub const MDATA: u32 = 17;
    pub const DECL: u32 = 18;
    pub const END: u32 = 19;
    pub const BYTES: u32 = 20;
}

/// A version 2 flag byte sets this bit when the type carries flags.
const HAS_FLAGS: u8 = 0x20;

const BINDERS: u32 = 4;
const INFO_HASH_BYTES: usize = 8;
const END_BYTES: usize = 12;
const VARINT_MORE: u8 = 0x80;
const VARINT_BITS: u8 = 0x7f;
const U32_BYTES: usize = 5;
const U32_LAST: u8 = 0x0f;
const U64_BYTES: usize = 10;
const U64_LAST: u8 = 0x01;

fn corrupt(e: impl Display) -> ExportError {
    invalid(format!("blean: {e}"))
}

fn truncated<T>() -> Result<T> {
    Err(invalid("blean: truncated record"))
}

fn line(r: &Record<'_>, buf: &mut Vec<u8>) -> Result<Value> {
    buf.clear();
    Ndjson::new(&mut *buf).record(None, r).map_err(corrupt)?;
    Ok(serde_json::from_slice(buf)?)
}

struct Cur<'b> {
    b: &'b [u8],
    at: usize,
}

impl<'b> Cur<'b> {
    #[inline(always)]
    fn byte(&mut self) -> Result<u8> {
        let Some(&x) = self.b.get(self.at) else {
            return truncated();
        };
        self.at += 1;
        Ok(x)
    }

    #[inline(always)]
    fn varint(&mut self, max: usize, last: u8) -> Result<u64> {
        let x = self.byte()?;
        if x & VARINT_MORE == 0 {
            return Ok(u64::from(x));
        }
        let mut v = u64::from(x & VARINT_BITS);
        for i in 1..max {
            let x = self.byte()?;
            v |= u64::from(x & VARINT_BITS) << (7 * i);
            if x & VARINT_MORE == 0 {
                if i == max - 1 && x > last {
                    break;
                }
                return Ok(v);
            }
        }
        Err(invalid("blean: bad varint"))
    }

    #[inline(always)]
    fn u32(&mut self) -> Result<u32> {
        self.varint(U32_BYTES, U32_LAST).map(|v| v as u32)
    }

    #[inline(always)]
    fn u64(&mut self) -> Result<u64> {
        self.varint(U64_BYTES, U64_LAST)
    }

    fn bool(&mut self) -> Result<bool> {
        match self.byte()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(invalid("blean: bad bool")),
        }
    }

    fn take(&mut self, n: usize) -> Result<&'b [u8]> {
        let Some(s) = self.b.get(self.at..self.at.saturating_add(n)) else {
            return truncated();
        };
        self.at += n;
        Ok(s)
    }

    fn str(&mut self) -> Result<&'b str> {
        let n = self.u32()? as usize;
        let s = self.take(n)?;
        str::from_utf8(s).map_err(|_| invalid("blean: bad utf-8"))
    }

    fn binding(&mut self) -> Result<(u32, u32, u32)> {
        if self.u32()? >= BINDERS {
            return Err(invalid("blean: bad binder"));
        }
        Ok((self.u32()?, self.u32()?, self.u32()?))
    }

    fn skip_info(&mut self) -> Result<()> {
        self.take(INFO_HASH_BYTES)?;
        self.u32()?;
        self.byte()?;
        Ok(())
    }

    fn record(&mut self, start: usize) -> Result<Record<'b>> {
        let (r, rest) =
            postcard::take_from_bytes::<Record<'b>>(&self.b[start..]).map_err(corrupt)?;
        self.at = self.b.len() - rest.len();
        Ok(r)
    }

    /// Version 2 follows an inductive record with one flag byte per type.
    fn flags(&mut self, r: &mut Record<'_>) -> Result<()> {
        let Record::Decl(Decl::Inductive { types, .. }) = r else {
            return Ok(());
        };
        for t in types.iter_mut() {
            t.flags = match self.byte()? {
                0 => None,
                b @ HAS_FLAGS..=0x3f => IndFlags::from_bits(b ^ HAS_FLAGS),
                _ => return Err(invalid("blean: bad inductive flags")),
            };
        }
        Ok(())
    }
}

fn records(c: &Counts) -> usize {
    c.names as usize + c.levels as usize + c.exprs as usize
}

fn take_id(next: &mut u32) -> u32 {
    *next += 1;
    *next - 1
}

pub fn import<'a>(arena: &'a Arena, bytes: &[u8]) -> Result<Store<'a>> {
    read(arena, bytes, None)?.finish()
}

pub(super) fn read<'a>(
    arena: &'a Arena,
    bytes: &[u8],
    base: Option<&'a Store<'a>>,
) -> Result<Importer<'a>> {
    let c = blean::counts(bytes).map_err(corrupt)?;
    let v2 = bytes.starts_with(&MAGIC_V2);
    // Every record takes at least a byte, so a damaged tail cannot ask for more than the file holds.
    let lines = records(&c).min(bytes.len()) * BYTES_PER_LINE;
    let mut im = Importer::new(arena, lines);
    if let Some(b) = base {
        im = im.on(b, lines);
    }
    let mut cur = Cur {
        b: &bytes[MAGIC.len()..],
        at: 0,
    };
    let mut next = Counts::default();
    let mut us = Vec::new();
    let mut buf = Vec::new();
    for n in 0usize.. {
        let start = cur.at;
        let t = cur.u32()?;
        if n == 0 && t != tag::META {
            return Err(invalid("missing export metadata"));
        }
        let done = match t {
            tag::META if n > 0 => Err(invalid("metadata after the first record")),
            tag::META | tag::DECL => {
                let mut r = cur.record(start)?;
                if v2 {
                    cur.flags(&mut r)?;
                }
                line(&r, &mut buf).and_then(|v| im.general(&v, n == 0))
            }
            tag::END => {
                let end: Counts = postcard::from_bytes(cur.take(END_BYTES)?).map_err(corrupt)?;
                if end != next || cur.at != cur.b.len() {
                    return Err(invalid("blean: bad end record"));
                }
                return Ok(im);
            }
            tag::NAME_STR => {
                let i = take_id(&mut next.names);
                let pre = cur.u32()?;
                im.do_str(i, pre, cur.str()?)
            }
            tag::NAME_NUM => {
                let i = take_id(&mut next.names);
                let pre = cur.u32()?;
                im.do_num(i, pre, cur.u64()?)
            }
            tag::SUCC => {
                let i = take_id(&mut next.levels);
                im.do_succ(i, cur.u32()?)
            }
            tag::MAX | tag::IMAX => {
                let i = take_id(&mut next.levels);
                let a = cur.u32()?;
                im.do_max(i, a, cur.u32()?, t == tag::IMAX)
            }
            tag::PARAM => {
                let i = take_id(&mut next.levels);
                im.do_param(i, cur.u32()?)
            }
            t => {
                let i = take_id(&mut next.exprs);
                let done = expr(&mut im, &mut cur, &mut us, t, i);
                cur.skip_info()?;
                done
            }
        };
        done.map_err(|e| e.at("record", n))?;
    }
    unreachable!()
}

/// Imports records as an exporter writes them, with no encoding in between.
pub struct Records<'a> {
    im: Option<Importer<'a>>,
    next: Counts,
    n: usize,
    buf: Vec<u8>,
    done: Option<Result<Store<'a>>>,
}

impl<'a> Records<'a> {
    pub fn new(arena: &'a Arena, records: usize) -> Self {
        Self {
            im: Some(Importer::new(arena, records * BYTES_PER_LINE)),
            next: Counts::default(),
            n: 0,
            buf: Vec::new(),
            done: None,
        }
    }

    /// A sink whose records extend `base`, as [`super::extend`] reads an export.
    pub fn on(arena: &'a Arena, base: &'a Store<'a>) -> Self {
        let mut r = Self::new(arena, 0);
        r.im = r.im.map(|im| im.on(base, 0));
        r
    }

    /// Records `e` unless a record already failed.
    pub fn fail(&mut self, e: ExportError) {
        self.done.get_or_insert(Err(e));
        self.im = None;
    }

    /// The store, or the first error a record raised.
    pub fn finish(self) -> Result<Store<'a>> {
        self.done
            .unwrap_or_else(|| Err(invalid("export ended without an end record")))
    }

    fn take(&mut self, r: &Record<'_>) -> Result<()> {
        let Some(im) = self.im.as_mut() else {
            return Err(invalid("record after the end record"));
        };
        let (n, i) = (self.n, self.next.assign(r).unwrap_or_default());
        self.n += 1;
        if n == 0 && !matches!(r, Record::Meta(_)) {
            return Err(invalid("missing export metadata"));
        }
        match r {
            Record::Meta(_) if n > 0 => Err(invalid("metadata after the first record")),
            Record::Meta(_) | Record::Decl(_) => {
                line(r, &mut self.buf).and_then(|v| im.general(&v, n == 0))
            }
            Record::End(_) => {
                let im = self.im.take().expect("importer is live");
                self.done = Some(im.finish());
                Ok(())
            }
            Record::NameStr { pre, str } => im.do_str(i, *pre, str),
            Record::NameNum { pre, i: k } => im.do_num(i, *pre, *k),
            Record::Succ(l) => im.do_succ(i, *l),
            Record::Max(a, b) => im.do_max(i, *a, *b, false),
            Record::IMax(a, b) => im.do_max(i, *a, *b, true),
            Record::Param(p) => im.do_param(i, *p),
            Record::BVar(v) => im.do_bvar(i, *v),
            Record::Sort(l) => im.do_sort(i, *l),
            Record::Const { name, us } => im.do_const(i, *name, us),
            Record::App { fun, arg } => im.do_app(i, *fun, *arg),
            Record::Lam(b) => im.do_binder(i, b.name, b.ty, b.body, true),
            Record::Pi(b) => im.do_binder(i, b.name, b.ty, b.body, false),
            Record::Let {
                name,
                ty,
                value,
                body,
                nondep,
            } => im.do_let(i, *name, *ty, *value, *body, *nondep),
            Record::Nat(d) => im.do_nat(i, d),
            Record::Str(s) => im.do_strlit(i, s),
            Record::Bytes(b) => im.do_byteslit(i, &bytes::of_bytes(b)),
            Record::Proj {
                type_name,
                idx,
                struct_,
            } => im.do_proj(i, *type_name, *idx, *struct_),
            Record::MData(e) => im.alias(i, *e),
        }
        .map_err(|e| e.at("record", n))
    }
}

/// Keeps the first error for [`Records::finish`] and stops the exporter with a stand-in.
impl Sink for &mut Records<'_> {
    type Output = ();

    fn record(&mut self, _: Option<u32>, r: &Record<'_>) -> olean_export::Result<()> {
        self.take(r).map_err(|e| {
            let msg = e.to_string();
            self.fail(e);
            olean_export::Error::Corrupt(msg)
        })
    }

    fn finish(self) -> olean_export::Result<()> {
        Ok(())
    }
}

#[inline(always)]
fn expr(im: &mut Importer<'_>, cur: &mut Cur<'_>, us: &mut Vec<u32>, t: u32, i: u32) -> Result<()> {
    match t {
        tag::BVAR => im.do_bvar(i, cur.u64()?),
        tag::SORT => im.do_sort(i, cur.u32()?),
        tag::CONST => {
            let name = cur.u32()?;
            us.clear();
            for _ in 0..cur.u32()? {
                us.push(cur.u32()?);
            }
            im.do_const(i, name, us)
        }
        tag::APP => {
            let f = cur.u32()?;
            im.do_app(i, f, cur.u32()?)
        }
        tag::LAM | tag::PI => {
            let (name, ty, body) = cur.binding()?;
            im.do_binder(i, name, ty, body, t == tag::LAM)
        }
        tag::LET => {
            let (name, ty, value, body) = (cur.u32()?, cur.u32()?, cur.u32()?, cur.u32()?);
            im.do_let(i, name, ty, value, body, cur.bool()?)
        }
        tag::NAT => im.do_nat(i, cur.str()?),
        tag::STR => im.do_strlit(i, cur.str()?),
        tag::BYTES => {
            let n = cur.u32()? as usize;
            im.do_byteslit(i, &bytes::of_bytes(cur.take(n)?))
        }
        tag::PROJ => {
            let (n, idx) = (cur.u32()?, cur.u64()?);
            im.do_proj(i, n, idx, cur.u32()?)
        }
        tag::MDATA => im.alias(i, cur.u32()?),
        _ => Err(invalid("blean: unknown record")),
    }
}

pub(super) fn map(file: &File) -> io::Result<Option<Mapped>> {
    let mut head = [0; MAGIC.len()];
    if (&*file).read_exact(&mut head).is_err() || !sniff(&head) {
        (&*file).rewind()?;
        return Ok(None);
    }
    // SAFETY: the export must not be modified or truncated while mapped (truncation raises SIGBUS).
    let map = unsafe { super::map_file(file)? };
    #[cfg(feature = "native")]
    {
        map.advise(memmap2::Advice::Sequential).ok();
        map.advise(memmap2::Advice::WillNeed).ok();
    }
    Ok(Some(map))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn reference<'a>(arena: &'a Arena, bytes: &[u8]) -> Result<Store<'a>> {
        let c = blean::counts(bytes).map_err(corrupt)?;
        let mut sink = Records::new(arena, records(&c));
        if let Err(e) = blean::read(bytes, &mut sink) {
            sink.fail(corrupt(e));
        }
        sink.finish()
    }

    use crate::term::decl::{Declar, Flags};
    use crate::term::expr::Expr;
    use crate::term::level::Level;
    use crate::term::ptr::{ExprPtr, LevelPtr};
    use std::collections::HashMap;
    use std::hash::{BuildHasher, Hash, RandomState};

    /// Structural fingerprints, since interned hashes mix in arena addresses.
    struct Fp(RandomState, HashMap<*const Expr<'static>, u64>);

    impl Fp {
        fn h(&self, x: impl Hash) -> u64 {
            self.0.hash_one(x)
        }

        fn level(&self, l: LevelPtr<'_>) -> u64 {
            match *l {
                Level::Zero => self.h(0),
                Level::Succ(a, _) => self.h((1, self.level(a))),
                Level::Max(a, b, _) => self.h((2, self.level(a), self.level(b))),
                Level::IMax(a, b, _) => self.h((3, self.level(a), self.level(b))),
                Level::Param(n, _) => self.h((4, n.to_string())),
            }
        }

        fn expr(&mut self, e: ExprPtr<'_>) -> u64 {
            let key = (e.as_ref() as *const Expr<'_>).cast::<Expr<'static>>();
            if let Some(&f) = self.1.get(&key) {
                return f;
            }
            let f = match *e {
                Expr::Var { idx, .. } => self.h((0, idx)),
                Expr::Sort { level, .. } => self.h((1, self.level(level))),
                Expr::Const { name, levels, .. } => {
                    let ls: Vec<u64> = levels.iter().map(|&l| self.level(l)).collect();
                    self.h((2, name.to_string(), ls))
                }
                Expr::App { fun, arg, .. } => {
                    let x = (3, self.expr(fun), self.expr(arg));
                    self.h(x)
                }
                Expr::Lam { ty, body, .. } => {
                    let x = (4, self.expr(ty), self.expr(body));
                    self.h(x)
                }
                Expr::Pi { ty, body, .. } => {
                    let x = (5, self.expr(ty), self.expr(body));
                    self.h(x)
                }
                Expr::Let { data, .. } => {
                    let x = (
                        6,
                        self.expr(data.ty),
                        self.expr(data.val),
                        self.expr(data.body),
                        data.nondep,
                    );
                    self.h(x)
                }
                Expr::Proj { name, idx, e, .. } => {
                    let x = (7, name.to_string(), idx, self.expr(e));
                    self.h(x)
                }
                Expr::NatLit { n, .. } => self.h((8, n.to_string())),
                Expr::StrLit { s, .. } => self.h((9, s.s)),
                Expr::BytesLit { s, .. } => self.h((10, s.s)),
                Expr::Local { id, ty, .. } => {
                    let x = (10, id, self.expr(ty));
                    self.h(x)
                }
            };
            self.1.insert(key, f);
            f
        }
    }

    type Summary = ([usize; 4], Vec<(String, u64, Option<u64>, Option<u8>)>);

    fn summary(fp: &mut Fp, r: Result<Store<'_>>) -> Option<Summary> {
        let s = r.ok()?;
        let st = &s.stats;
        fp.1.clear();
        let decls = s
            .declars
            .iter()
            .map(|d| {
                let value = d.unfoldable().map(|(v, _)| fp.expr(v));
                let flags = match d {
                    Declar::Ind(t) => t.flags.map(Flags::bits),
                    _ => None,
                };
                (d.name().to_string(), fp.expr(d.ty()), value, flags)
            })
            .collect();
        Some((
            [st.names, st.levels, st.expressions, st.declarations],
            decls,
        ))
    }

    const FIXTURES: [&[u8]; 6] = [
        include_bytes!("../../tests/fixtures/blean/bytes-literal.blean"),
        include_bytes!("../../tests/fixtures/blean/invalid-nested-parameter.blean"),
        include_bytes!("../../tests/fixtures/blean/mutual.blean"),
        include_bytes!("../../tests/fixtures/blean/nested.blean"),
        include_bytes!("../../tests/fixtures/blean/primitives.blean"),
        include_bytes!("../../tests/fixtures/blean/theorem-reduction.blean"),
    ];

    const FLIPS: [u8; 2] = [0x01, 0x80];
    /// Coprime to the common record lengths.
    const STRIDE: usize = 7;

    #[test]
    fn hand_reader_agrees_with_decoder_on_damaged_files() {
        let fp = &mut Fp(RandomState::new(), HashMap::new());
        for bytes in FIXTURES {
            let arena = Arena::new();
            let want = summary(fp, reference(&arena, bytes));
            assert_eq!(summary(fp, import(&arena, bytes)), want);
            for at in (MAGIC.len()..bytes.len() - END_BYTES).step_by(STRIDE) {
                for flip in FLIPS {
                    let mut b = bytes.to_vec();
                    b[at] ^= flip;
                    let arena = Arena::new();
                    let (want, got) = (reference(&arena, &b), import(&arena, &b));
                    let (got, want) = (summary(fp, got), summary(fp, want));
                    assert_eq!(got, want, "byte {at} ^ {flip:#x}");
                }
            }
        }
    }
}
