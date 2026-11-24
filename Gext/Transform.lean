import Lean
import Mathlib
import Gext.Equalities
import Gext.Target
import Gext.Unpack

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

def transform (names : Array Name) (goal : Bool) : TacticM Unit := do
  -- snapshot BEFORE any rewriting
  let before ← names.mapM fun n => withMainContext do
    return ((← getLCtx).findFromUserName? n).map (·.type)
  let wasEq ← withMainContext do
    return (← getMainTarget).isEq

  -- rewrite inequalities
  for n in names do
    evalTactic (← `(tactic| try simp only [ne_eq] at $(mkIdent n):ident))

  -- transform selected hypotheses
  for n in names do
    transformTarget (.hypothesis n)

  -- transform the goal
  if goal then
    transformTarget .goal

  for n in names do
    evalTactic (← `(tactic| try set_option push_neg.use_distrib true in
      push Not at $(mkIdent n):ident))

  -- post-processing
  if (← getGoals).isEmpty then return
  for (n, b) in names.zip before do
    let now ← withMainContext do
      return ((← getLCtx).findFromUserName? n).map (·.type)
    if now != b then destructExists n
  if goal && wasEq then introVars 8

end Gext
