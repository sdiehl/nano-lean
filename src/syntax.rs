use crate::lexer::Token;
use crate::term::names::{ARRAY_MK, BYTE_ARRAY_MK, LIST_CONS, LIST_NIL, UINT8, UINT8_OF_NAT};
use crate::{Error, level::Level};
use logos::Logos;
use num_bigint::BigUint;
use std::{
    collections::{BTreeMap, HashMap},
    fmt,
};
use unbound::{InstantiateCtx, Support, prelude::*};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Natural(pub BigUint);

impl Alpha for Natural {
    fn support(&self) -> Support {
        Support::default()
    }
    fn aeq(&self, other: &Self) -> bool {
        self == other
    }
    fn close(&mut self, _: usize, _: &[AnyName]) {}
    fn open(&mut self, _: usize, _: &[AnyName]) {}
    fn fv_in(&self, _: &mut Vec<AnyName>) {}
}
impl<V> Subst<V> for Natural {
    fn instantiate_with(&self, _: usize, _: &mut InstantiateCtx<'_, V>) -> Option<Self> {
        Some(self.clone())
    }
    fn is_var(&self) -> Option<SubstName<V>> {
        None
    }
    fn subst(&self, _: &Name<V>, _: &V) -> Self {
        self.clone()
    }
}

pub type Binder = Bind<Name<Expr>, Shared<Expr>>;

#[derive(Clone, Debug, Alpha, Subst)]
pub enum Expr {
    Nat(Natural),
    Str(String),
    Var(Name<Expr>),
    Sort(Level),
    Const(String, Vec<Level>),
    App(Shared<Expr>, Shared<Expr>),
    Proj(String, usize, Shared<Expr>),
    Pi(Shared<Expr>, Binder),
    Lam(Shared<Expr>, Binder),
    Let(Shared<Expr>, Shared<Expr>, Binder),
}

impl Expr {
    pub fn nat(value: impl Into<BigUint>) -> Self {
        Self::Nat(Natural(value.into()))
    }
    /// A byte array literal in constructor form.
    pub fn bytes(bytes: impl DoubleEndedIterator<Item = u8>) -> Self {
        let at0 = |n: &str| Self::Const(n.into(), vec![Level::Nat(0)]);
        let ty = || Self::constant(UINT8);
        let list = bytes.rev().fold(at0(LIST_NIL).app(ty()), |tail, b| {
            let x = Self::constant(UINT8_OF_NAT).app(Self::nat(b));
            at0(LIST_CONS).app(ty()).app(x).app(tail)
        });
        Self::constant(BYTE_ARRAY_MK).app(at0(ARRAY_MK).app(ty()).app(list))
    }

    pub fn substitute_levels(&self, levels: &BTreeMap<String, Level>) -> Result<Self, Error> {
        if levels
            .iter()
            .all(|(name, value)| value == &Level::Param(name.clone()))
        {
            return Ok(self.clone());
        }
        fn shared(
            e: &Shared<Expr>,
            levels: &BTreeMap<String, Level>,
            memo: &mut HashMap<usize, Shared<Expr>>,
        ) -> Result<Shared<Expr>, Error> {
            let key = e.as_ptr() as usize;
            if let Some(e) = memo.get(&key) {
                return Ok(e.clone());
            }
            let out = Shared::new(go(e, levels, memo)?);
            memo.insert(key, out.clone());
            Ok(out)
        }
        fn go(
            e: &Expr,
            levels: &BTreeMap<String, Level>,
            memo: &mut HashMap<usize, Shared<Expr>>,
        ) -> Result<Expr, Error> {
            let binder =
                |b: &Binder, memo: &mut HashMap<usize, Shared<Expr>>| -> Result<Binder, Error> {
                    Ok(bind(b.pattern().clone(), shared(b.body(), levels, memo)?))
                };
            Ok(match e {
                Expr::Nat(_) | Expr::Str(_) => e.clone(),
                Expr::Var(n) => Expr::Var(n.clone()),
                Expr::Sort(u) => Expr::Sort(u.substitute(levels)?),
                Expr::Const(n, us) => Expr::Const(
                    n.clone(),
                    us.iter()
                        .map(|u| u.substitute(levels))
                        .collect::<Result<_, _>>()?,
                ),
                Expr::App(f, a) => Expr::App(shared(f, levels, memo)?, shared(a, levels, memo)?),
                Expr::Proj(n, i, e) => Expr::Proj(n.clone(), *i, shared(e, levels, memo)?),
                Expr::Pi(a, b) => Expr::Pi(shared(a, levels, memo)?, binder(b, memo)?),
                Expr::Lam(a, b) => Expr::Lam(shared(a, levels, memo)?, binder(b, memo)?),
                Expr::Let(a, v, b) => Expr::Let(
                    shared(a, levels, memo)?,
                    shared(v, levels, memo)?,
                    binder(b, memo)?,
                ),
            })
        }
        go(self, levels, &mut HashMap::new())
    }
    pub fn constant(name: impl Into<String>) -> Self {
        Self::Const(name.into(), Vec::new())
    }
    pub fn app(self, arg: Self) -> Self {
        Self::App(Shared::new(self), Shared::new(arg))
    }
    pub fn pi(name: Name<Self>, domain: Self, body: Self) -> Self {
        Self::Pi(Shared::new(domain), bind(name, Shared::new(body)))
    }
    pub fn lam(name: Name<Self>, domain: Self, body: Self) -> Self {
        Self::Lam(Shared::new(domain), bind(name, Shared::new(body)))
    }
    pub fn let_(name: Name<Self>, ty: Self, value: Self, body: Self) -> Self {
        Self::Let(
            Shared::new(ty),
            Shared::new(value),
            bind(name, Shared::new(body)),
        )
    }
}

fn reserved(s: &str) -> bool {
    let mut tokens = Token::lexer(s);
    matches!(tokens.next(), Some(Ok(t)) if !matches!(t, Token::Ident(_)) && tokens.span() == (0..s.len()))
}

impl fmt::Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fn go(e: &Expr, scope: &mut NameScope, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match e {
                Expr::Nat(n) => write!(f, "{}", n.0),
                Expr::Str(s) => write!(f, "{s:?}"),
                Expr::Var(n) => write!(f, "{}", scope.get(n)),
                Expr::Sort(Level::Nat(0)) => write!(f, "Prop"),
                Expr::Sort(Level::Nat(1)) => write!(f, "Type"),
                Expr::Sort(n) => write!(f, "(Sort {n})"),
                Expr::Const(n, us) => {
                    write!(f, "@{n}")?;
                    if !us.is_empty() {
                        write!(
                            f,
                            ".{{{}}}",
                            us.iter()
                                .map(ToString::to_string)
                                .collect::<Vec<_>>()
                                .join(", ")
                        )?;
                    }
                    Ok(())
                }
                Expr::App(a, b) => {
                    write!(f, "(")?;
                    go(a, scope, f)?;
                    write!(f, " ")?;
                    go(b, scope, f)?;
                    write!(f, ")")
                }
                Expr::Proj(n, i, e) => {
                    write!(f, "(proj {n} {i} ")?;
                    go(e, scope, f)?;
                    write!(f, ")")
                }
                Expr::Pi(ty, b) | Expr::Lam(ty, b) | Expr::Let(ty, _, b) => {
                    let (n, body) = b.unbind_ref();
                    let hint = match n.string() {
                        Some(s) if reserved(s) => Name::<Expr>::new(format!("{s}_")),
                        _ => n.clone(),
                    };
                    let display = scope.pick(&hint, &body.fv());
                    match e {
                        Expr::Pi(..) => write!(f, "(forall ({display} : ")?,
                        Expr::Lam(..) => write!(f, "(fun ({display} : ")?,
                        _ => write!(f, "(let {display} : ")?,
                    }
                    go(ty, scope, f)?;
                    match e {
                        Expr::Pi(..) => write!(f, "), ")?,
                        Expr::Lam(..) => write!(f, ") => ")?,
                        Expr::Let(_, value, _) => {
                            write!(f, " := ")?;
                            go(value, scope, f)?;
                            write!(f, " in ")?;
                        }
                        _ => unreachable!(),
                    }
                    scope.push(&n, display);
                    go(&body, scope, f)?;
                    scope.pop();
                    write!(f, ")")
                }
            }
        }
        go(self, &mut NameScope::new(&self.fv()), f)
    }
}
