/-
Copyright (c) 2026 Philip Alexander Büttner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Alexander Büttner
-/
module

public meta import Gext.Transform

/-!
# Tactic `gext`

This defines the tactic `gext`which can recive variables for unpacking like `x` or `y` as well as a location.
Based on this information it applies all the needed steps to change a proofs state and unpack variables if needed.
-/

open Lean Meta Elab Tactic

namespace Gext

/--
`gext` unpacks equalities by extensionality like `ext` and expands upon it as it works on hypotheses and under neagtions.

- `gext`rewrites the goal using applicable `ext_iff` lemmas and introduces the new variables.

- `gext x y` does the same as `gext` but uses the given names `x` and `y` for the introduced variables.

- `gext at h` rewrites the hypothesis `h` using applicable `ext_iff` lemmas. If `h` turns into an existential Statement
  it is unpacked with `obtain`

- `gext at h ⊢` and `gext at *` work on several targets at once.

Example:

example (f g : ℕ → ℕ ) (h : f ≠ g) : ∃ x, f x ≠ g x := by
  gext at h
  use x
 -/
elab "gext" vars:(ppSpace colGt rintroPat)* loc?:(Lean.Parser.Tactic.location)? : tactic =>
  withMainContext do
    match loc?.map expandLocation with
    | none => transform #[] true vars
    | some (.targets ts goal) =>
        transform (← (← getFVarIds ts).mapM (·.getUserName)) goal vars
    | some .wildcard =>
        let names := (← getLCtx).foldl (init := #[]) fun acc d =>
          if d.isImplementationDetail then acc else acc.push d.userName
        transform names true vars

end Gext
