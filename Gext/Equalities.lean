/-
Copyright (c) 2026 Philip Alexander Büttner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Alexander Büttner
-/
module

public import Lean

/-!
# Finding equations and corresponding extensionality lemmas

This file defines three functions `collectEqs`, `iffApplies` and `extIffCandidates`.

- `collectEqs` recursively traverses a given expression `e` and returns an array
 of all the types `α` of equalities inside of `e`.

- `iffApplies` is a check to ensure the extensionality lemmas found by `extIffCAndidates`
 rewirte equations of the type `ty`.

- `extIffCAndidates` uses `collectEqs`, `iffApplies` and `getExtTheorems`
to find suitable extensionality lemmas to which it appends "_iff".
This is used to return a duplicate free array of `ext_iff` lemmas
that match the type of eqality in a expression.

## Implementation notes

`collectEqs` is traverses every node of the expressions tree even if irrelevant.
It could be improved to skip irrelevant nodes and thus improving runtime.

`iffApplies` is a  check. The lemma lookup by `extIffCandidates` should already
return only suitable lemmas, so the check is expected to always succeed. It is kept so that
an unsuitable lemma is never passed

`extIffCandidates` only uses `ext` lemmas with a `_iff`counterpart to ensure,
 that it works on goals and hypotheses instead of only the former.
-/

public section

open Lean Meta

namespace Gext

/-- Runs `k ty` for every equation `_ = _ : ty` in `e` and concatenates the results. -/
partial def collectEqs {α : Type} (k : Expr → MetaM (Array α)) (e : Expr) :
    MetaM (Array α) := do
  let here ← match e.eq? with
    | some (ty, _, _) => k ty
    | none => pure #[]
  let below ← match e with
    | .app f x => do pure ((← collectEqs k f) ++ (← collectEqs k x))
    | .lam n t b bi | .forallE n t b bi => do
        pure ((← collectEqs k t) ++
          (← withLocalDecl n bi t fun x => collectEqs k (b.instantiate1 x)))
    | .letE n t v b _ => do
        pure ((← collectEqs k t) ++ (← collectEqs k v) ++
          (← withLetDecl n t v fun x => collectEqs k (b.instantiate1 x)))
    | .mdata _ e | .proj _ _ e => collectEqs k e
    | _ => pure #[]
  return here ++ below

/-- Checks that the `ext_iff` lemma rewrites equations of the type `ty`. -/
def iffApplies (iffName : Name) (ty : Expr) : MetaM Bool :=
  withoutModifyingState do
    let c ← mkConstWithFreshMVarLevels iffName
    let (_, _, body) ← forallMetaTelescopeReducing (← inferType c)
    let some (lhs, _) := body.iff? | return false
    let some (ty', _, _) := lhs.eq? | return false
    isDefEq ty ty'

/--
Collects names of `ext_iff` lemmas that can rewrite
some equation in `e` while also removing duplicates.
-/
def extIffCandidates (e : Expr) : MetaM (Array Name) := do
  let names ← collectEqs (fun ty => do
    let mut out : Array Name := #[]
    for thm in ← Lean.Meta.Ext.getExtTheorems ty do
      let iffName := thm.declName.appendAfter "_iff"
      if (← getEnv).contains iffName then
        if ← iffApplies iffName ty then
          out := out.push iffName
    return out) (← instantiateMVars e)
  return names.toList.eraseDups.toArray

end Gext
