use super::{InductiveBlock, Recursor, demand};
use crate::kernel::prelude::*;

impl Environment {
    pub(super) fn validate_inductive_export(
        &self,
        actual: &InductiveBlock,
        expected: &InductiveBlock,
    ) -> Result<()> {
        demand(
            actual.types.len() == expected.types.len()
                && actual.constructors.len() == expected.constructors.len(),
            "incorrect inductive declaration count",
        )?;
        demand(
            actual.recursors.len() == expected.recursors.len(),
            "incorrect recursor count",
        )?;
        for (a, e) in actual.types.iter().zip(&expected.types) {
            demand(
                a.name == e.name
                    && a.params == e.params
                    && a.all == e.all
                    && a.constructors == e.constructors
                    && a.num_params == e.num_params
                    && a.num_indices == e.num_indices
                    && a.num_nested == e.num_nested,
                "incorrect inductive metadata",
            )?;
            demand(
                a.recursive == e.recursive
                    && e.reflexive.is_none_or(|r| {
                        a.reflexive == Some(r) || a.reflexive.is_none() && a.flags.is_some()
                    }),
                "incorrect inductive recursion metadata",
            )?;
        }
        for e in &expected.constructors {
            let a = actual
                .constructors
                .iter()
                .find(|c| c.name == e.name)
                .ok_or_else(|| Error::Rejected("missing constructor".into()))?;
            let mut tc = self.checker(&e.params);
            tc.sort(&a.ty)?;
            demand(tc.conv(&a.ty, &e.ty)?, "incorrect constructor type")?;
        }
        for e in &expected.recursors {
            let a = actual
                .recursors
                .iter()
                .find(|r| r.name == e.name)
                .ok_or_else(|| Error::Rejected("missing recursor".into()))?;
            self.validate_recursor(a, e, &expected.types[0].params)?;
        }
        Ok(())
    }

    fn validate_recursor(&self, a: &Recursor, e: &Recursor, type_params: &[String]) -> Result<()> {
        demand(
            a.all == e.all
                && a.num_params == e.num_params
                && a.num_indices == e.num_indices
                && a.num_motives == e.num_motives
                && a.num_minors == e.num_minors
                && a.k == e.k,
            "incorrect recursor metadata",
        )?;
        // Lean compares recursors by equality, so the elimination universe keeps its name.
        demand(
            a.params == e.params,
            if e.params.len() == type_params.len() {
                "invalid large elimination from proposition"
            } else {
                "incorrect recursor universe parameters"
            },
        )?;
        let mut tc = self.checker(&e.params);
        if !a.ty.aeq(&e.ty) {
            tc.sort(&a.ty)?;
            demand(tc.conv(&a.ty, &e.ty)?, "incorrect recursor type")?;
        }
        demand(
            a.rules.len() == e.rules.len(),
            "incorrect recursor rule count",
        )?;
        for (ar, er) in a.rules.iter().zip(&e.rules) {
            demand(
                ar.constructor == er.constructor && ar.num_fields == er.num_fields,
                "incorrect recursor rule metadata",
            )?;
            if !ar.rhs.aeq(&er.rhs) {
                let ty = tc.infer(&er.rhs)?;
                tc.check(&ar.rhs, &ty)?;
                demand(
                    tc.conv(&ar.rhs, &er.rhs)?,
                    "incorrect recursor computation rule",
                )?;
            }
        }
        Ok(())
    }
}
