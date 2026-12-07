/-
Copyright (c) 2026 Philip Alexander Büttner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Alexander Büttner
-/
module

public import Lean

/-!
# Targets of `gext`

This file defines `Gext.TransformTarget`, which says whether `gext` works on a hypothesis or on
the goal. It also provides two helpers: `Gext.targetExpr?` reads the expression at a target,
and `Gext.targetLoc` builds the matching `at ...` location for tactics such as `simp only`.
-/

public section

open Lean Meta Elab Tactic

namespace Gext

/-- A place `gext` works on: a hypothesis, given by its user name, or the main goal. -/
inductive TransformTarget where
  | hypothesis (name : Name)
  | goal

/-- The current type of `target`, or `none` if the hypothesis does not exist. -/
def targetExpr? (target : TransformTarget) : TacticM (Option Expr) :=
  withMainContext do
    match target with
    | .hypothesis n =>
        match (← getLCtx).findFromUserName? n with
        | none => return none
        | some d => return some (← instantiateMVars d.type)
    | .goal => return some (← instantiateMVars (← getMainTarget))

/-- The location syntax for `target`: `at h` for the hypothesis `h`, and `at ⊢` for the goal. -/
def targetLoc (target : TransformTarget) :
    TacticM (TSyntax ``Lean.Parser.Tactic.location) :=
  match target with
  | .hypothesis n => `(Lean.Parser.Tactic.location| at $(mkIdent n):ident)
  | .goal => `(Lean.Parser.Tactic.location| at ⊢)

end Gext
