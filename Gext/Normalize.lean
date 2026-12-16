/-
Copyright (c) 2026 Philip Alexander Büttner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Alexander Büttner
-/
module

public import Gext.Attribute
public import Mathlib
public import Gext.Target

/-!
# Normalization for gext

This file defines `Gext.gextNormalize`.
It uses `gext_norm` to normalize a given `target` based on the registered lemmas.

## Implementation notes

The lemmas in `gext_norm` normalize negations, so that `gext` can rewrite and unpack
them. The set serves as a starting point and can be expanded upon using:
`attribute [gext_norm] my_lemma`.
Removing lemmas is possible too, but could reduce the scope of `gext`.
For example when `not_forall` is removed a hypothesis `¬ ∀ x, p x`
is no longer turned into `∃ x, ¬ p x`.
-/

public section

open Lean Meta Elab Tactic

namespace Gext

attribute [gext_norm] ne_eq not_forall not_exists not_and_or not_or not_not not_imp not_iff

attribute [gext_rel] Set.subset_def Finset.subset_iff Pi.le_def

/-- Is `t` a inclusion or inequality that gext can unfold. -/
def isRel (t : Expr) : Bool :=
  t.isAppOf ``LE.le || t.isAppOf ``HasSubset.Subset


/-- Uses the `gext_rel` simp set to expand supported relations. -/
def gextExpRel (target : TransformTarget) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let loc ← targetLoc target
  try
    evalTactic (← `(tactic| simp only [gext_rel] $loc:location))
  catch _ => pure ()

/-- Uses the `gext_norm`simp set to normalize equations at `target`. -/
def gextNormalize (target : TransformTarget) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let loc ← targetLoc target
  try evalTactic (← `(tactic| simp only [gext_norm] $loc:location))
  catch _ => pure ()

end Gext
