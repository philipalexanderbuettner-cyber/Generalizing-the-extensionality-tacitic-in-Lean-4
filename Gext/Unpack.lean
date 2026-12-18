/-
Copyright (c) 2026 Philip Alexander Büttner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Alexander Büttner
-/
module

public import Gext.Target

/-!
# Unpacking the results of `gext`

This file provides the steps that make the rewritten statements usable in a proof. `Gext.destructExists`
splits a hypothesis `h : ∃ x, p x` into a variable `x` and `h : p x`, and `Gext.introVars`
introduces the goals variables `∀ x, p x`. If the goal is a conjunction, `Gext.splitAnd`
splits it and treats each part on their own. Variable names come from `Gext.NamePool`, the
names the user gave (as in `gext x y`), and fall back to the statements binder names.

## Implementation notes

The `NamePool` is a mutable list shared by all steps, so each step can take the next name
without passing the list along. `Gext.splitAnd` restores the pool before each
part of a conjunction, so that every part utilizes the same names.
-/

public section

open Lean Meta Elab Tactic

namespace Gext

/-- The pattern the user gave `gext x y` They are used up in order. -/
abbrev PatternPool := List (TSyntax `rintroPat)

/-- Checks if given `ty` is an existential. If it is `some n` is returned otherwise nothing -/
def existsBinderName? (ty : Expr) : Option Name :=
  if ty.isAppOf ``Exists then
    match ty.appArg! with
    | .lam n .. => some n
    | _ => none
  else none

/-- Takes the first pattern from `pool` and returns it with the remaining patterns. -/
def nextPattern (pool : PatternPool) : Option (TSyntax `rintroPat) × PatternPool :=
  match pool with
  | [] => (none, [])
  | p :: ps => (some p, ps)


def toRCasesPat (p : TSyntax `rintroPat) : TacticM (TSyntax `rcasesPat) := do
  match Lean.Elab.Tactic.RCases.expandRIntroPats #[p] with
  | #[q] => pure q
  | _ => throwErrorAt p "This pattern cannot be used for a hypothesis"

/-- Split the goal `A ∧ B` and run `k` on each part; every part sees the same names. -/
def splitAnd (pool : PatternPool) (k : TacticM PatternPool) : TacticM PatternPool := do
  let rest := (← getGoals).drop 1
  let gs ← (← getMainGoal).apply (mkConst ``And.intro)
  let mut out : List MVarId := []
  let mut left : List PatternPool := []
  for g in gs do
    setGoals [g]
    left := left ++ [← k]
    out := out ++ (← getGoals)
  setGoals (out ++ rest)
  return left.foldl (fun a b => if b.length < a.length then b else a) pool

/-- Repeatedly uses `obtain ⟨x, h⟩ := h` as long as the hypothesis is an `∃` statement. -/
partial def destructExists (pool : PatternPool) (n : Name) (fuel : Nat := 8) :
    TacticM PatternPool := do
  if fuel == 0 || (← getGoals).isEmpty then return pool
  let name? ← withMainContext do
    match (← getLCtx).findFromUserName? n with
    | none => return none
    | some d => return existsBinderName? (← instantiateMVars d.type)
  let some fallback := name? | return pool
  let (pattern?, remaining) := nextPattern pool
  let pat : TSyntax `rcasesPat ← match pattern? with
    | some p => toRCasesPat p
    | none => withMainContext do
        let x := mkIdent ((← getLCtx).getUnusedName fallback.eraseMacroScopes)
        `(rcasesPat| $x:ident)
  let h := mkIdent n
  evalTactic (← `(tactic| rcases $h:ident with ⟨$pat:rcasesPat, $h:ident⟩))
  destructExists remaining n (fuel - 1)

/-- Introduce `∀` binders, splitting conjunctions on the way. -/
partial def introVars (pool : PatternPool) : Nat → TacticM PatternPool
  | 0 => pure pool
  | fuel + 1 => do
      if (← getGoals).isEmpty then return pool
      let t ← withMainContext getMainTarget
      if t.isForall && (t.bindingBody!.hasLooseBVars || !pool.isEmpty)
        then
          match pool with
            | p :: ps =>
              evalTactic (← `(tactic| rintro $p:rintroPat))
              introVars ps fuel
            | [] =>
            let x ← withMainContext do
              pure (mkIdent ((← getLCtx).getUnusedName t.bindingName!.eraseMacroScopes))
            evalTactic (← `(tactic| intro $x:ident))
            introVars [] fuel
      else if t.isAppOf ``And then
        splitAnd pool (introVars pool fuel)
      else
        return pool


end Gext
