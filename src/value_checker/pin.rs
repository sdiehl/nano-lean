//! Digests a declaration with everything its type and body mention, so that a primitive no
//! equation can test is trusted only as a definition Lean ships. A theorem counts by name alone,
//! as does the axiom a module view puts in its place: neither unfolds, and the terms that use one
//! fix what it states.
//!
//! `cargo run --release --example pins EXPORT` prints the digests a new Lean release needs.

use crate::term::decl::{Declar, Info};
use crate::term::expr::Expr;
use crate::term::intern::{Names, Store};
use crate::term::level::Level;
use crate::term::name::Name;
use crate::term::ptr::{ExprPtr, LevelPtr, NamePtr};
use crate::term::{FxHashMap, FxHashSet};

type Digest = [u8; 32];

/// Lean's own closures stay far below both. Past them a declaration is simply not Lean's.
const DEPTH: u32 = 512;
const DECLARS: usize = 4096;

/// The digests of `pins` over every release from Lean 4.26 to 4.38, oldest first.
const SHIPPED: &[&str] = &[
    // Nat.div
    "f23971db4c8c7ce0ddb829584aaab4f842b7c3e6234214a28e74f15db9da8848",
    "a0bd273fc814279c63aa367bc15a89a1d44030fd945d44b3e290374a3d7865ce",
    "bf1b3956ec264af2157a940a71eea540409440be30a4e2300c541808329c73d3",
    "04353372e4c0a7d0bd1726840959643b9193742e0ccd050940d94d7c27135348",
    "2247142ad1fd0018601f18f33e3503648f523d3433f457ed44947185f42d4706",
    // Nat.mod
    "c59f3b240b1fe2e0176e1cbeefa574b763b0aff647d38c066c5e369fd3297a82",
    "021c47195cf632b48fca5cefafe961f8712d1b33af0e144120bc0b3a6c484050",
    "fd757042826061b4c7ccc5709c237a10d95b584a817ed9e03fb9c473aff4ae91",
    "0779ee78dc7ba96edd2b841da00b39b93501ebd7c4b605ad6868422fde5d6ba4",
    "c4e838278cf73dd35ad1e48d04f96ef9b1a32998402fde55a1f3948ecd94a856",
    // Nat.gcd
    "014f6c3006a5ccba7de3f459c793bf5d50592c86a9aa54cb6a82894c1e0b038f",
    "2031a03bfa87468d303666236feff5cca9339734e058e57294474ab02b655618",
    "e33c3a57c26e4a35522ab87c9b66022d0fe62ae21c2e3d5115b1570113b1de6e",
    "cb53aadced610aae8306f95920b57ebaee6c9ef4fa73f7b13d38e3f90d72a164",
    "e2fff8c074915f8991e4f3998b81541cb1883c3c01e84c5a478ee2ad0574a959",
    "69cd0f3070285aff7c8a7502d24f5d33193ae5fdae4a22947ad6698150a41389",
    // Nat.land
    "80eac3a3e441cbd95c6718b2341801c9c1a6c498223ff4bca921a53c81bbfdec",
    "1e6bce0652fb0f90efbb76db9fd3fd926bca0f8be7080779a53c0aeaf7a429a5",
    "dca1b52ff763caabe8048efb622380590941d68855054117e0d2f2b13ba1369e",
    "c9616f152226861b02fb7265793904383f78f31d4f8db2228e6eac760301a184",
    "62f7f9e71c4c79b9d213d0e3f9af3fd7df1ea75a6831afa2abf59117e99eb34f",
    "3f42d8ed159ce7ae3ab559a46e0a01968d3df763ba907861091a8aaf496d0599",
    "d221b26ef37695a8f1cc394dc7ebf6ec922c2d4786756c946336148a1bedff84",
    "6da3f1085d667ef23faaba4c9262a00e230cb3582e3c1d8db83ad5b6ade8fc61",
    // Nat.lor
    "90d1695e57c88230eb9c13ac1a6043d00d2194476816ba12a2fd72c2c140fb1a",
    "e9563bdd95b83b28a3355ce6a563c7931635c1039285018a44db69982d19f751",
    "14eab6a9be7c2859be73161ac3c5b0b9e74009fb2194ebc7f57c955ad20e2500",
    "a7ba4d8136265db95b0d4cbcca451fa217c0fb31b3138f987e8c6d403f7fc2e7",
    "19e668df6d0f97b5c03c70855ed4084a2520f4fb1b9817c459e303a19d866c66",
    "bf2ea1ae07b6434c7bc29aa0ec02374e224c11e00fafa3010d92252abe0ace40",
    "0773479e51872f1009f921d7d2ce3724beb19a7ae5a8224dd89bcef64e4da5f4",
    "b06d7a234fb2ad5aef85256a89bdf5d6488bb43dbfdcd81f6ecd8868b28365ba",
    // Nat.xor
    "1142396c275ca3932d86f775d66e610117e5095143102fc4ae4a624b938f68ca",
    "ed002dcfaef820643459e86a5de602b30a92c72fdc1edbe3847093f22cbad273",
    "3da8335ef9ef352ad3b468f72ad727b98c4359bb4b9c9e27496b1ca10bf74da3",
    "01898a9ae968456facddef98efae3d0ddb56df62b01c260e2c5064f780fb5118",
    "789d8f04bd360f82961189a39ec253b2615c14d559cbc152afbfd15fd639f984",
    "7b29d6511ef14f3bb20a22961912fabe7f6dfac8ddc74c6e13526ae9bde44ac9",
    "3f49394d5149fc6ef4a84358ebe8ce5a10cd040fa16de4e2d9a8bc6687f72a2d",
    "9a0918eddba820d3e0157aebf0945ee2796930e1922b7c603b3fe0fc566d58c3",
    // String
    "9f739cca259de41a95e49855112adb4873e8ee6c9b1a0fc13fcfe0ebb4e7fa64",
    "dae80805f625355b9bd75ee5d026eb0ec03eb3bb855468191f52c6406b74064e",
    "ac8d06d8fbfac0e4970f2ebda7456fa78e8670ea8d558e935e9bbb11d4e4d98f",
    "33c947d437f91346e4cd1580550dbe0d5352b3175b8bf55710ef2954a2e19bc2",
    "d7737d46267102a3c46d9e11e1e4c2150667eb5ede4f7b527133b016d03cbfc2",
    "b0eba40ec34d5e7eaac5c3c2968d371b2f966a5f9c57778b6301a72c757c052c",
    // String in a module view
    "23acaf5749a65b224f7c18efde90ffa3efc6a34ab9313859e3932d8c0af92efe",
    "f5ea997e3fb95c090c7174b14bb29a148daf3fc9515bf4c0657534ad93267c81",
    "df925fe1ef60607765a287514a0015d0c7e041fa6f11dc16efe7d886df5a495a",
    "042ed0b227dea78ab6a7a9f632ae3e609a1d68758cb24498d14a3e18ce1c3885",
    "bf82ebdaaa83020af00ef8332ef158dc0ffa37d1e31fd55c54fba24e79c563f3",
    "4a24f420efdb6c4f3423f0dc54f536fca8830613f6a0d2daa789ff42da7d9507",
];

fn node(tag: u8, parts: &[&[u8]]) -> Digest {
    let mut h = blake3::Hasher::new();
    h.update(&[tag]);
    for p in parts {
        h.update(&(p.len() as u64).to_le_bytes()).update(p);
    }
    *h.finalize().as_bytes()
}

#[derive(Default)]
struct Pin<'a> {
    names: FxHashMap<NamePtr<'a>, Digest>,
    levels: FxHashMap<LevelPtr<'a>, Digest>,
    exprs: FxHashMap<ExprPtr<'a>, Digest>,
    queued: FxHashSet<NamePtr<'a>>,
    todo: Vec<NamePtr<'a>>,
}

impl<'a> Pin<'a> {
    fn name(&mut self, n: NamePtr<'a>, depth: u32) -> Option<Digest> {
        if let Some(d) = self.names.get(&n) {
            return Some(*d);
        }
        let below = depth.checked_sub(1)?;
        let d = match n.kind {
            Name::Anon => node(0, &[]),
            Name::Str(p, s, _) => node(1, &[&self.name(p, below)?, s.s.as_bytes()]),
            Name::Num(p, i, _) => node(2, &[&self.name(p, below)?, &i.to_le_bytes()]),
        };
        self.names.insert(n, d);
        Some(d)
    }

    fn konst(&mut self, n: NamePtr<'a>) -> Option<Digest> {
        if self.queued.insert(n) {
            self.todo.push(n);
        }
        self.name(n, DEPTH)
    }

    fn konsts(&mut self, ns: &[NamePtr<'a>]) -> Option<Vec<u8>> {
        let ns: Option<Vec<_>> = ns.iter().map(|&n| self.konst(n)).collect();
        Some(ns?.concat())
    }

    fn level(&mut self, l: LevelPtr<'a>, depth: u32) -> Option<Digest> {
        if let Some(d) = self.levels.get(&l) {
            return Some(*d);
        }
        let below = depth.checked_sub(1)?;
        let d = match *l {
            Level::Zero => node(3, &[]),
            Level::Succ(a, _) => node(4, &[&self.level(a, below)?]),
            Level::Max(a, b, _) => node(5, &[&self.level(a, below)?, &self.level(b, below)?]),
            Level::IMax(a, b, _) => node(6, &[&self.level(a, below)?, &self.level(b, below)?]),
            Level::Param(n, _) => node(7, &[&self.name(n, below)?]),
        };
        self.levels.insert(l, d);
        Some(d)
    }

    fn levels(&mut self, ls: &[LevelPtr<'a>]) -> Option<Vec<u8>> {
        let ls: Option<Vec<_>> = ls.iter().map(|&l| self.level(l, DEPTH)).collect();
        Some(ls?.concat())
    }

    fn expr(&mut self, e: ExprPtr<'a>, depth: u32) -> Option<Digest> {
        if let Some(d) = self.exprs.get(&e) {
            return Some(*d);
        }
        let below = depth.checked_sub(1)?;
        let d = match *e {
            Expr::Var { idx, .. } => node(8, &[&u64::from(idx).to_le_bytes()]),
            Expr::Sort { level, .. } => node(9, &[&self.level(level, DEPTH)?]),
            Expr::Const { name, levels, .. } => {
                node(10, &[&self.konst(name)?, &self.levels(&levels)?])
            }
            Expr::App { fun, arg, .. } => {
                node(11, &[&self.expr(fun, below)?, &self.expr(arg, below)?])
            }
            Expr::Lam { ty, body, .. } => {
                node(12, &[&self.expr(ty, below)?, &self.expr(body, below)?])
            }
            Expr::Pi { ty, body, .. } => {
                node(13, &[&self.expr(ty, below)?, &self.expr(body, below)?])
            }
            Expr::Let { data, .. } => node(
                14,
                &[
                    &self.expr(data.ty, below)?,
                    &self.expr(data.val, below)?,
                    &self.expr(data.body, below)?,
                ],
            ),
            Expr::Proj { name, idx, e, .. } => node(
                15,
                &[
                    &self.konst(name)?,
                    &(idx as u64).to_le_bytes(),
                    &self.expr(e, below)?,
                ],
            ),
            Expr::NatLit { n, .. } => node(16, &[&n.to_bytes_le()]),
            Expr::StrLit { s, .. } => node(17, &[s.s.as_bytes()]),
            Expr::BytesLit { s, .. } => node(18, &[s.s.as_bytes()]),
            _ => return None,
        };
        self.exprs.insert(e, d);
        Some(d)
    }

    fn declar(&mut self, d: &Declar<'a>) -> Option<Digest> {
        let Info { name, uparams, ty } = *d.info();
        let (tag, body) = match d {
            Declar::Quot(_) => (20, vec![]),
            Declar::Thm(..) | Declar::Axiom(_) => {
                return Some(node(21, &[&self.name(name, DEPTH)?]));
            }
            Declar::Opaque(..) => (22, vec![]),
            Declar::Def(_, v, _) => (23, self.expr(*v, DEPTH)?.to_vec()),
            Declar::Ind(i) => {
                let all = self.konsts(i.all)?;
                let ctors = self.konsts(i.ctors)?;
                (
                    24,
                    node(24, &[&all, &ctors, &i.num_params.to_le_bytes()]).to_vec(),
                )
            }
            Declar::Ctor(c) => (25, self.konst(c.induct)?.to_vec()),
            Declar::Rec(r) => {
                let mut rules = self.konsts(r.all)?;
                for r in r.rules {
                    rules.extend(self.konst(r.ctor)?);
                    rules.extend(self.expr(r.rhs, DEPTH)?);
                }
                (26, rules)
            }
        };
        let name = self.name(name, DEPTH)?;
        let uparams = self.levels(&uparams)?;
        Some(node(tag, &[&name, &uparams, &self.expr(ty, DEPTH)?, &body]))
    }
}

/// The digest of `roots` and all they depend on, or `None` if that is incomplete or oversized.
fn digest<'a>(store: &Store<'a>, roots: &[Option<NamePtr<'a>>]) -> Option<String> {
    let mut pin = Pin::default();
    for &root in roots {
        // An axiom's digest is its name alone, so it would pass for any other.
        if matches!(store.declars[root?.decl_idx()? as usize], Declar::Axiom(_)) {
            return None;
        }
        pin.konst(root?)?;
    }
    let mut all = Vec::new();
    while let Some(n) = pin.todo.pop() {
        if all.len() == DECLARS {
            return None;
        }
        all.push(pin.declar(&store.declars[n.decl_idx()? as usize])?);
    }
    all.sort_unstable();
    Some(
        blake3::Hash::from_bytes(node(27, &[&all.concat()]))
            .to_hex()
            .to_string(),
    )
}

fn text<'a>(n: &Names<'a>) -> [Option<NamePtr<'a>>; 4] {
    [n.string, n.string_of_list, n.char_of_nat, n.uint8_of_nat]
}

/// Whether some Lean release declares `op` just as `store` does.
pub(super) fn ships<'a>(store: &Store<'a>, op: Option<NamePtr<'a>>) -> bool {
    digest(store, &[op]).is_some_and(|d| SHIPPED.contains(&&*d))
}

/// Whether some Lean release declares `String`, and all that builds its literals, as `store` does.
pub(super) fn ships_text<'a>(store: &Store<'a>) -> bool {
    digest(store, &text(&store.names)).is_some_and(|d| SHIPPED.contains(&&*d))
}

/// The digest of every pinned primitive, for `SHIPPED`.
pub fn pins<'a>(store: &Store<'a>) -> Vec<(&'static str, Option<String>)> {
    let n = &store.names;
    let ops = [
        ("Nat.div", n.nat_div),
        ("Nat.mod", n.nat_mod),
        ("Nat.gcd", n.nat_gcd),
        ("Nat.land", n.nat_land),
        ("Nat.lor", n.nat_lor),
        ("Nat.xor", n.nat_xor),
    ];
    let ops = ops
        .into_iter()
        .map(|(path, op)| (path, digest(store, &[op])));
    ops.chain([("String", digest(store, &text(n)))]).collect()
}
