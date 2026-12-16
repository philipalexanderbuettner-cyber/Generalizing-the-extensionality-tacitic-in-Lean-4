/-
Copyright (c) 2026 Philip Alexander Büttner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Alexander Büttner
-/
module

public import Gext.Equalities
public import Gext.Normalize
public import Gext.Unpack

/-!
# The main transformation using extensionality

This file defines `Gext.transform`, the tactics starting point. For each hypothesis called with
`at ...` it calls `Gext.gextAt`, which normalizes the hypothesis, rewrites it with the
fitting `ext_iff` lemmas, and normalizes it again if something changed. Hypotheses that
changed are then unpacked using `Gext.destructExists`. If a goal is included, `Gext.gextGoal`
does the same for the goal and introduces the variables with `Gext.introVars`.

## Implementation notes

Conjunctions are split  in the goal. A goal such as `P ∧ f = g` is split first, because the
`∀` produced by the tactic would otherwise stay inside the conjunction, where `intro` cannot
access it. In a hypothesis no split is needed because the rewrite works in place, and the `∀`
statements inside the resulting conjunction can be used directly, for example with `exact h.1 x`.
-/

public section

open Lean Meta Elab Tactic

namespace Gext

/--
Rewrite `target` with the applicable `ext_iff` lemmas until nothing changes.
Always returns `changed` no matter if something changed.
-/
def transformTarget (target : TransformTarget) (fuel : Nat := 8) : TacticM Bool := do
  let loc ← targetLoc target
  let mut changed := false
  for _ in [:fuel] do
    if (← getGoals).isEmpty then break
    let some before ← targetExpr? target | break
    let iffs ← withMainContext (extIffCandidates before)
    if iffs.isEmpty then break
    let ids := iffs.map mkIdent
    try
      evalTactic (← `(tactic| simp only [$[$ids:ident],*] $loc:location))
    catch _ => break
    if (← getGoals).isEmpty then break
    let some after ← targetExpr? target | break
    if after == before then break
    changed := true
  return changed

def isGextGoal (t : Expr) : Bool :=
  t.isEq || isRel t

/--
Normalizes `target` using `Gext.gextNormalize`.
Then uses `Gext.transformTarget` to apply `ext_iff` lemmas.
If something changed normalizes again.
-/

def gextAt (target : TransformTarget) : TacticM Unit := do
  gextNormalize target
  if (← getGoals).isEmpty then return
  let some t ← targetExpr? target | return
  if isRel t then
    gextExpRel target
    if (← getGoals).isEmpty then return
    gextNormalize target
  if (← getGoals).isEmpty then return
  if ← transformTarget target then
    gextNormalize target


/-- Helper function to check if a conjunctions leaf is a equation or a relation. -/
partial def hasGextLeaf (t : Expr) : Bool :=
  if t.isAppOf ``And then
    hasGextLeaf t.appFn!.appArg! ||
    hasGextLeaf t.appArg!
  else
    isGextGoal t

/--
If a goal is a conjunction with an equality inside the conjunction is split
and the parts are handled recursively.
If the goal is just a equality its handled by `gextAt` and then unpacked
by `introVars` if its a `∀` statement.
-/
partial def gextGoal (pool : PatternPool) (top : Bool := true) : TacticM PatternPool := do
  if (← getGoals).isEmpty then return pool
  let t ← withMainContext do
    instantiateMVars (← getMainTarget)
  if t.isAppOf ``And && hasGextLeaf t then
    return ← splitAnd pool (gextGoal pool false)
  else if top || isGextGoal t then
    gextAt .goal
    if (← getGoals).isEmpty then return pool
    let newTarget ← withMainContext do
      instantiateMVars (← getMainTarget)
    if isGextGoal t || isGextGoal newTarget then
      introVars pool 8
    else
      return pool
  else
    return pool


/--
Recieves all the hypotheses `hyps`that need to be processed, whether the `goal` is included
as well as the variable names `vars` if provided by the user.
Rewrites the `hyps` using `gextAt` stops if a `simp` closed the goal.
Otherwise each hypothesis is compared with its `before` version if unchanged nothing happens.
`destrucExists` is called on changed hypotheses.If a hypothesis became an existential it´s unpacked.
If a `goal` is included it is handled by `gextGoal`
-/
def transform (hyps : Array Name) (goal : Bool)
    (vars : Array (TSyntax `rintroPat)) : TacticM Unit := do
  let goalsBefore ← getGoals
  let mut pool : PatternPool := vars.toList
  let before ← hyps.mapM fun n =>
    targetExpr? (.hypothesis n)
  for n in hyps do
    gextAt (.hypothesis n)
  if (← getGoals).isEmpty then return
  for (n, b) in hyps.zip before do
    if (← targetExpr? (.hypothesis n)) != b then
      pool ← destructExists pool n
  if goal then
    pool ← gextGoal pool
  let goalsAfter ← getGoals
  if !goalsAfter.isEmpty && goalsAfter == goalsBefore then
    throwError "´gext´ made no progress as no equation with a applicable
    extensionality lemma has been found."
  for p in pool do
    logWarningAt p "`gext`: this pattern was not used"

end Gext
