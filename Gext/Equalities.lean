import Lean

open Lean Meta Elab Tactic

namespace Gext

partial def collectEqs {α : Type} (k : Expr → MetaM (Array α)) (e : Expr) :
    MetaM (Array α) := do
  let e ← instantiateMVars e
  let here ← match e.eq? with
    | some (ty, _, _) => k ty
    | none => pure #[]
  let below ← match e with
    | .app f x => do
        pure ((← collectEqs k f) ++ (← collectEqs k x))
    | .lam n t b bi => do
        let ta ← collectEqs k t
        let ba ← withLocalDecl n bi t fun x => collectEqs k (b.instantiate1 x)
        pure (ta ++ ba)
    | .forallE n t b bi => do
        let ta ← collectEqs k t
        let ba ← withLocalDecl n bi t fun x => collectEqs k (b.instantiate1 x)
        pure (ta ++ ba)
    | .letE n t v b _ => do
        let ta ← collectEqs k t
        let va ← collectEqs k v
        let ba ← withLetDecl n t v fun x => collectEqs k (b.instantiate1 x)
        pure (ta ++ va ++ ba)
    | .mdata _ e => collectEqs k e
    | .proj _ _ e => collectEqs k e
    | _ => pure #[]
  return here ++ below

def iffApplies (iffName : Name) (ty : Expr) : MetaM Bool :=
  withoutModifyingState do
    let c ← mkConstWithFreshMVarLevels iffName
    let (_, _, body) ← forallMetaTelescopeReducing (← inferType c)
    let some (lhs, _) := body.iff? | return false
    let some (ty', _, _) := lhs.eq? | return false
    isDefEq ty ty'

def extIffCandidates (e : Expr) : MetaM (Array Name) := do
  let names ← collectEqs (fun ty => do
    let mut out : Array Name := #[]
    for thm in ← Lean.Meta.Ext.getExtTheorems ty do
      let iffName := thm.declName.appendAfter "_iff"
      if (← getEnv).contains iffName then
        if ← iffApplies iffName ty then
          out := out.push iffName
    return out) e
  return names.foldl (init := #[]) fun acc n =>
    if acc.contains n then acc else acc.push n

end Gext
