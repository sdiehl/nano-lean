use super::inductive::{Constructor, InductiveType, spine};
use super::prelude::*;
use super::{Expr, Level};
use crate::term::names::{
    ARRAY_MK, BOOL, BOOL_FALSE, BOOL_TRUE, BYTE_ARRAY, BYTE_ARRAY_MK, CHAR, CHAR_OF_NAT, LIST,
    LIST_CONS, LIST_NIL, NAT, NAT_ADD, NAT_BEQ, NAT_BLE, NAT_DIV, NAT_GCD, NAT_LAND, NAT_LOR,
    NAT_MOD, NAT_MUL, NAT_POW, NAT_SHL, NAT_SHR, NAT_SUB, NAT_SUCC, NAT_XOR, NAT_ZERO, STRING,
    STRING_OF_LIST, UINT8, UINT8_OF_NAT,
};
use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::{ToPrimitive, Zero};

// Past these caps the primitive declines and the definition unfolds, as in Lean.
const BIG_EXP: u64 = 1 << 24;
const MAX_RESULT_BITS: u64 = 1 << 26;

pub(super) fn symbol(path: &str, encoded: bool) -> String {
    if encoded {
        serde_json::to_string(&path.split('.').collect::<Vec<_>>())
            .expect("serializing strings cannot fail")
    } else {
        path.into()
    }
}

const RESERVED: [(&str, usize); 27] = [
    (NAT, 0),
    (NAT_ZERO, 0),
    (NAT_SUCC, 0),
    (NAT_ADD, 0),
    (NAT_SUB, 0),
    (NAT_MUL, 0),
    (NAT_POW, 0),
    (NAT_MOD, 0),
    (NAT_DIV, 0),
    (NAT_GCD, 0),
    (NAT_LAND, 0),
    (NAT_LOR, 0),
    (NAT_XOR, 0),
    (NAT_SHL, 0),
    (NAT_SHR, 0),
    (NAT_BEQ, 0),
    (NAT_BLE, 0),
    (BOOL, 0),
    (BOOL_TRUE, 0),
    (BOOL_FALSE, 0),
    (CHAR, 0),
    (CHAR_OF_NAT, 0),
    (STRING, 0),
    (STRING_OF_LIST, 0),
    (LIST, 1),
    (LIST_NIL, 1),
    (LIST_CONS, 1),
];

fn signature(name: &str, params: &[String], encoded: bool) -> Expr {
    let c = |s: &str| Expr::Const(symbol(s, encoded), vec![]);
    let arrow = |a: Expr, b: Expr| Expr::pi(Name::new("_"), a, b);
    let ty = || Expr::Sort(Level::Nat(1));
    let u = || Level::Param(params[0].clone());
    let list = |l: Level, a: Expr| Expr::Const(symbol(LIST, encoded), vec![l]).app(a);
    let a = Name::new("A");
    let av = || Expr::Var(a.clone());
    let elem = || Expr::Sort(Level::Succ(Box::new(u())));
    match name {
        NAT | BOOL | CHAR | STRING => ty(),
        NAT_ZERO => c(NAT),
        NAT_SUCC => arrow(c(NAT), c(NAT)),
        NAT_BEQ | NAT_BLE => arrow(c(NAT), arrow(c(NAT), c(BOOL))),
        BOOL_TRUE | BOOL_FALSE => c(BOOL),
        CHAR_OF_NAT => arrow(c(NAT), c(CHAR)),
        STRING_OF_LIST => arrow(list(Level::Nat(0), c(CHAR)), c(STRING)),
        LIST => arrow(elem(), elem()),
        LIST_NIL => Expr::pi(a.clone(), elem(), list(u(), av())),
        LIST_CONS => Expr::pi(
            a.clone(),
            elem(),
            arrow(av(), arrow(list(u(), av()), list(u(), av()))),
        ),
        _ => arrow(c(NAT), arrow(c(NAT), c(NAT))),
    }
}

/// Rejects a declaration that reuses a primitive name with a different signature.
pub(super) fn validate(name: &str, params: &[String], ty: &Expr) -> Result<()> {
    let encoded = name.starts_with('[');
    let Some(&(prim, arity)) = RESERVED.iter().find(|(p, _)| name == symbol(p, encoded)) else {
        return Ok(());
    };
    if params.len() == arity && ty.aeq(&signature(prim, params, encoded)) {
        Ok(())
    } else {
        Err(reserved(name))
    }
}

fn reserved(name: &str) -> Error {
    Error::Rejected(format!("reserved primitive name: {name}"))
}

fn literal_type(name: &str) -> Option<&'static str> {
    let encoded = name.starts_with('[');
    [NAT, BOOL, STRING]
        .into_iter()
        .find(|p| name == symbol(p, encoded))
}

/// Rejects a literal type declared as anything but an inductive. A literal is typed by name alone.
pub(super) fn validate_plain(name: &str) -> Result<()> {
    literal_type(name).map_or(Ok(()), |_| Err(reserved(name)))
}

/// Rejects a literal type whose constructors are not the ones its literals reduce to.
pub(super) fn validate_inductive(ty: &InductiveType, constructors: &[Constructor]) -> Result<()> {
    let encoded = ty.name.starts_with('[');
    let named = |expected: [&str; 2]| {
        ty.constructors
            .iter()
            .eq(&expected.map(|c| symbol(c, encoded)))
    };
    let has_fields = |name: &String| {
        constructors
            .iter()
            .any(|c| c.name == *name && c.num_fields > 0)
    };
    let canonical = match literal_type(&ty.name) {
        Some(NAT) => named([NAT_ZERO, NAT_SUCC]),
        Some(BOOL) => named([BOOL_FALSE, BOOL_TRUE]),
        Some(_) => matches!(&ty.constructors[..], [ctor] if has_fields(ctor)),
        None => true,
    };
    if canonical {
        Ok(())
    } else {
        Err(reserved(&ty.name))
    }
}

#[derive(Clone, Copy)]
pub(super) enum NatOp {
    Succ,
    Add,
    Sub,
    Mul,
    Pow,
    Div,
    Mod,
    Gcd,
    Beq,
    Ble,
    Land,
    Lor,
    Xor,
    ShiftLeft,
    ShiftRight,
}

const NAT_OPS: [(&str, NatOp, usize); 15] = [
    ("succ", NatOp::Succ, 1),
    ("add", NatOp::Add, 2),
    ("sub", NatOp::Sub, 2),
    ("mul", NatOp::Mul, 2),
    ("pow", NatOp::Pow, 2),
    ("div", NatOp::Div, 2),
    ("mod", NatOp::Mod, 2),
    ("gcd", NatOp::Gcd, 2),
    ("beq", NatOp::Beq, 2),
    ("ble", NatOp::Ble, 2),
    ("land", NatOp::Land, 2),
    ("lor", NatOp::Lor, 2),
    ("xor", NatOp::Xor, 2),
    ("shiftLeft", NatOp::ShiftLeft, 2),
    ("shiftRight", NatOp::ShiftRight, 2),
];

impl NatOp {
    fn parse(name: &str) -> Option<(Self, usize)> {
        let op = name.strip_prefix("Nat.").or_else(|| {
            name.strip_prefix("[\"Nat\",\"")
                .and_then(|n| n.strip_suffix("\"]"))
        })?;
        NAT_OPS
            .iter()
            .find(|(n, ..)| *n == op)
            .map(|&(_, op, arity)| (op, arity))
    }

    fn apply(self, a: BigUint, b: BigUint) -> Option<BigUint> {
        Some(match self {
            Self::Add => a + b,
            Self::Sub if a >= b => a - b,
            Self::Sub => BigUint::ZERO,
            Self::Mul => a * b,
            Self::Div if b.is_zero() => BigUint::ZERO,
            Self::Div => a / b,
            Self::Mod if b.is_zero() => a,
            Self::Mod => a % b,
            Self::Gcd => a.gcd(&b),
            Self::Land => a & b,
            Self::Lor => a | b,
            Self::Xor => a ^ b,
            Self::Pow if a.bits() <= 1 && !b.is_zero() => a,
            Self::Pow => {
                let exp = b.to_u64().filter(|&e| e <= BIG_EXP)?;
                if a.bits().saturating_mul(exp) > MAX_RESULT_BITS {
                    return None;
                }
                a.pow(exp as u32)
            }
            Self::ShiftLeft if a.is_zero() => BigUint::ZERO,
            Self::ShiftLeft => a << b.to_u64().filter(|&s| s <= BIG_EXP)?,
            Self::ShiftRight => match b.to_u64() {
                Some(s) => a >> s,
                None => BigUint::ZERO,
            },
            Self::Succ | Self::Beq | Self::Ble => unreachable!(),
        })
    }
}

impl Checker<'_> {
    pub(super) fn builtin_name(&self, path: &str) -> String {
        let encoded = symbol(path, true);
        if self.env.declarations.contains_key(&encoded) {
            encoded
        } else {
            path.into()
        }
    }

    pub(super) fn builtin(&self, path: &str, levels: Vec<Level>) -> Expr {
        Expr::Const(self.builtin_name(path), levels)
    }

    pub(super) fn literal_type(&mut self, path: &str) -> Result<Expr> {
        let ty = self.builtin(path, vec![]);
        let sort = self.infer(&ty)?;
        if !self.conv(&sort, &Expr::Sort(Level::Nat(1)))? {
            return Err(Error::Rejected(format!("invalid literal type: {path}")));
        }
        Ok(ty)
    }

    pub(super) fn nat_constructor(&self, n: &BigUint) -> Expr {
        if n.is_zero() {
            self.builtin(NAT_ZERO, vec![])
        } else {
            self.builtin(NAT_SUCC, vec![]).app(Expr::nat(n - 1u32))
        }
    }

    pub(super) fn nat_literal_eq(&mut self, n: &BigUint, other: &Expr) -> Result<bool> {
        let (head, args) = spine(other);
        if let Expr::Const(name, levels) = head {
            if !levels.is_empty() {
                return Ok(false);
            }
            if name == self.builtin_name(NAT_ZERO) && args.is_empty() {
                return Ok(n.is_zero());
            }
            if name == self.builtin_name(NAT_SUCC) && args.len() == 1 && !n.is_zero() {
                return self.conv(&Expr::nat(n - 1u32), &args[0]);
            }
        }
        Ok(false)
    }

    /// The native operation `name` reduces by, unless its definition is not that operation.
    pub(super) fn native_op(&self, name: &str) -> Option<(NatOp, usize)> {
        NatOp::parse(name).filter(|_| !self.env.distrusted.contains(name))
    }

    /// Whether `String` wraps a `ByteArray`, as from Lean 4.38.
    fn string_over_bytes(&self) -> bool {
        let bytes = self.builtin_name(BYTE_ARRAY);
        let Some(info) = self.env.inductives.get(&self.builtin_name(STRING)) else {
            return false;
        };
        let [ctor] = info.constructors.as_slice() else {
            return false;
        };
        self.env.constructors.get(ctor).is_some_and(|c| {
            c.num_params == 0
                && matches!(&c.ty, Expr::Pi(d, _) if matches!(&**d, Expr::Const(n, _) if *n == bytes))
        })
    }

    /// Whether a `String` literal is its UTF-8 bytes outright, not whatever `String.ofList` builds.
    fn string_is_utf8(&self) -> bool {
        !self.env.distrusted.contains(&self.builtin_name(STRING)) && self.string_over_bytes()
    }

    /// The type of a string or byte array literal, once the constants that build it are declared.
    pub(super) fn text_type(&mut self, string: bool, empty: bool) -> Result<Expr> {
        let ty = self.literal_type(if string { STRING } else { BYTE_ARRAY })?;
        let bytes = if string {
            self.string_over_bytes()
        } else {
            self.decl(&self.builtin_name(BYTE_ARRAY_MK)).is_ok()
        };
        let needed = [
            (string && bytes, STRING_OF_LIST),
            (string && !empty, CHAR_OF_NAT),
            (bytes && !empty, UINT8_OF_NAT),
        ];
        for (_, name) in needed.into_iter().filter(|n| n.0) {
            self.decl(&self.builtin_name(name))?;
        }
        Ok(ty)
    }

    /// `String.ofList [Char.ofNat c, ...]`, unless the literal is its bytes and Lean never expands it.
    pub(super) fn string_constructor(&mut self, s: &str) -> Result<Option<Expr>> {
        if self.string_is_utf8() {
            return Ok(None);
        }
        let char_ty = self.builtin(CHAR, vec![]);
        let mut list = self
            .builtin(LIST_NIL, vec![Level::Nat(0)])
            .app(char_ty.clone());
        let cons = self.builtin(LIST_CONS, vec![Level::Nat(0)]).app(char_ty);
        for ch in s.chars().rev() {
            self.tick()?;
            let value = self.builtin(CHAR_OF_NAT, vec![]).app(Expr::nat(ch as u32));
            list = cons.clone().app(value).app(list);
        }
        Ok(Some(self.builtin(STRING_OF_LIST, vec![]).app(list)))
    }

    /// `Array.mk [UInt8.ofNat b, ...]`, what Lean projects out of a byte array literal.
    pub(super) fn byte_array_data(&mut self, bytes: &[u8]) -> Result<Expr> {
        let ty = self.builtin(UINT8, vec![]);
        let cons = self.builtin(LIST_CONS, vec![Level::Nat(0)]).app(ty.clone());
        let mut list = self.builtin(LIST_NIL, vec![Level::Nat(0)]).app(ty.clone());
        for &b in bytes.iter().rev() {
            self.tick()?;
            let value = self.builtin(UINT8_OF_NAT, vec![]).app(Expr::nat(b));
            list = cons.clone().app(value).app(list);
        }
        Ok(self
            .builtin(ARRAY_MK, vec![Level::Nat(0)])
            .app(ty)
            .app(list))
    }

    fn natural_value(&mut self, e: &Expr) -> Result<Option<BigUint>> {
        Ok(match self.whnf(e)? {
            Expr::Nat(n) => Some(n.0),
            Expr::Const(n, us) if us.is_empty() && n == self.builtin_name(NAT_ZERO) => {
                Some(BigUint::ZERO)
            }
            _ => None,
        })
    }

    pub(super) fn reduce_primitive(&mut self, head: &Expr, args: &[Expr]) -> Result<Option<Expr>> {
        let Expr::Const(name, levels) = head else {
            return Ok(None);
        };
        let Some((op, _)) = self
            .native_op(name)
            .filter(|&(_, arity)| levels.is_empty() && arity == args.len())
        else {
            return Ok(None);
        };
        if let NatOp::Succ = op {
            return Ok(self.natural_value(&args[0])?.map(|n| Expr::nat(n + 1u32)));
        }
        let Some(a) = self.natural_value(&args[0])? else {
            return Ok(None);
        };
        let Some(b) = self.natural_value(&args[1])? else {
            return Ok(None);
        };
        let value = match op {
            NatOp::Beq => a == b,
            NatOp::Ble => a <= b,
            op => return Ok(op.apply(a, b).map(Expr::nat)),
        };
        Ok(Some(self.builtin(
            if value { BOOL_TRUE } else { BOOL_FALSE },
            vec![],
        )))
    }
}
