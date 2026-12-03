import Lean
import Mathlib
import Gext.Equalities
import Gext.Target
import Gext.Unpack
import Gext.Normalize

set_option linter.style.header false
set_option linter.style.emptyLine false


open Lean Meta Elab Tactic

namespace Gext

def transformTarget (target : TransformTarget) (fuel : Nat := 8) : TacticM Unit := do
  for _ in [:fuel] do
    if (← getGoals).isEmpty then break

    -- Retrieve the expression and available lemmas
    let result ← withMainContext do
      match target with
      | .hypothesis n =>
          match (← getLCtx).findFromUserName? n with
          | none => return none
          | some decl =>
              let iffs ← extIffCandidates decl.type
              if iffs.isEmpty then return none
              return some (decl.type, iffs)

      | .goal =>
          let target ← instantiateMVars (← getMainTarget)
          let iffs ← extIffCandidates target
          if iffs.isEmpty then return none
          return some (target, iffs)

    let some (before, iffs) := result | break

    -- Convert the lemmas into ids
    let ids := iffs.map mkIdent

    -- Apply the lemmas
    match target with
    | .hypothesis n =>
        evalTactic (← `(tactic| try simp only [$[$ids:ident],*] at $(mkIdent n):ident))

    | .goal =>
        evalTactic (← `(tactic| try simp only [$[$ids:ident],*] at ⊢))

    if (← getGoals).isEmpty then break

    -- check if expression has changed
    let after ← withMainContext do
      match target with
      | .hypothesis n =>
          return ((← getLCtx).findFromUserName? n).map (fun decl => decl.type)

      | .goal =>
          return some (← instantiateMVars (← getMainTarget))

    -- Stop if expression is the same
    match after with
    | some t =>
        if t == before then break
    | none => break

  def gextAt (target : TransformTarget) : TacticM Unit := do
  let s ← saveState
  gextNormalize target
  if (← getGoals).isEmpty then return
  let some e1 ← targetExpr? target | return
  transformTarget target
  if (← getGoals).isEmpty then return
  let some e2 ← targetExpr? target | return
  if e2 == e1 then
    s.restore
  else
    gextNormalize target

partial def hasEqLeaf (t : Expr) : Bool :=
  if t.isAppOf ``And then hasEqLeaf t.appFn!.appArg! || hasEqLeaf t.appArg!
  else t.isEq

partial def gextConj (pool : IO.Ref (List Ident)) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let t ← withMainContext do instantiateMVars (← getMainTarget)
  if t.isAppOf ``And && hasEqLeaf t then
    let rest := (← getGoals).tail
    let saved ← pool.get
    let gs ← (← getMainGoal).apply (mkConst ``And.intro)
    let mut out : List MVarId := []
    for g in gs do
      pool.set saved            -- each branch uses the same names
      setGoals [g]
      gextConj pool
      out := out ++ (← getGoals)
    setGoals (out ++ rest)
  else if t.isEq then
    gextAt .goal
    introVars pool 8
  else
    pure ()                     -- leaf that isn't an equation: leave as is

def transform (hyps : Array Name) (goal : Bool) (vars : Array Ident) : TacticM Unit := do
  let pool ← IO.mkRef vars.toList
  let before ← hyps.mapM fun n => withMainContext do
    return ((← getLCtx).findFromUserName? n).map (·.type)

  for n in hyps do gextAt (.hypothesis n)

  if (← getGoals).isEmpty then return
  for (n, b) in hyps.zip before do
    let now ← withMainContext do
      return ((← getLCtx).findFromUserName? n).map (·.type)
    if now != b then destructExists pool n

  if goal then
    if (← getGoals).isEmpty then return
    let t ← withMainContext do instantiateMVars (← getMainTarget)
    if t.isAppOf ``And && hasEqLeaf t then
      gextConj pool
    else
      let wasEq := t.isEq
      gextAt .goal
      if wasEq then introVars pool 8

end Gext
