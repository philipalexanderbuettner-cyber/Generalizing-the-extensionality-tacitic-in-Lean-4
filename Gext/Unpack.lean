import Lean
import Gext.Target

open Lean Meta Elab Tactic

namespace Gext

def existsBinderName? (ty : Expr) : Option Name :=
  if ty.isAppOf ``Exists then
    match ty.appArg! with
    | .lam n .. => some n
    | _ => none
  else none

partial def destructExists (n : Name) (fuel : Nat := 8) : TacticM Unit := do
  if fuel == 0 || (← getGoals).isEmpty then return
  let name? ← withMainContext do
    match (← getLCtx).findFromUserName? n with
    | none => return none
    | some d => return existsBinderName? (← instantiateMVars d.type)
  let some w := name? | return
  let x ← withMainContext do
    pure (mkIdent ((← getLCtx).getUnusedName w.eraseMacroScopes))
  evalTactic (← `(tactic| obtain ⟨$x:ident, $(mkIdent n):ident⟩ := $(mkIdent n):ident))
  destructExists n (fuel - 1)

partial def introVars : Nat → TacticM Unit
  | 0 => pure ()
  | fuel + 1 => do
    if (← getGoals).isEmpty then return
    let t ← withMainContext getMainTarget
    if t.isForall then
      let x ← withMainContext do
        pure (mkIdent ((← getLCtx).getUnusedName t.bindingName!.eraseMacroScopes))
      evalTactic (← `(tactic| intro $x:ident))
      introVars fuel
    else if t.isAppOf ``And then
      let rest := (← getGoals).tail
      let gs ← (← getMainGoal).apply (mkConst ``And.intro)
      let mut out : List MVarId := []
      for g in gs do
        setGoals [g]
        introVars fuel
        out := out ++ (← getGoals)
      setGoals (out ++ rest)


end Gext
