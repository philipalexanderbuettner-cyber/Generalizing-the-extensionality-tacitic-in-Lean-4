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

def nextName (pool : IO.Ref (List Ident)) (fallback : Name) : TacticM Ident := do
  let given ← pool.modifyGet fun
    | [] => (none, [])
    | x :: xs => (some x, xs)
  match given with
  | some id => return id
  | none =>
    withMainContext do
      return mkIdent ((← getLCtx).getUnusedName fallback.eraseMacroScopes)

partial def destructExists (pool : IO.Ref (List Ident)) (n : Name) (fuel : Nat := 8) :
    TacticM Unit := do
  if fuel == 0 || (← getGoals).isEmpty then return
  let name? ← withMainContext do
    match (← getLCtx).findFromUserName? n with
    | none => return none
    | some d => return existsBinderName? (← instantiateMVars d.type)
  let some w := name? | return
  let x ← nextName pool w
  evalTactic (← `(tactic| obtain ⟨$x:ident, $(mkIdent n):ident⟩ := $(mkIdent n):ident))
  destructExists pool n (fuel - 1)

partial def introVars (pool : IO.Ref (List Ident)) : Nat → TacticM Unit
  | 0 => pure ()
  | fuel + 1 => do
    if (← getGoals).isEmpty then return
    let t ← withMainContext getMainTarget
    if t.isForall then
      let x ← nextName pool t.bindingName!
      evalTactic (← `(tactic| intro $x:ident))
      introVars pool fuel
    else if t.isAppOf ``And then
      let rest := (← getGoals).tail
      let saved ← pool.get
      let gs ← (← getMainGoal).apply (mkConst ``And.intro)
      let mut out : List MVarId := []
      for g in gs do
        pool.set saved
        setGoals [g]
        introVars pool fuel
        out := out ++ (← getGoals)
      setGoals (out ++ rest)

end Gext
