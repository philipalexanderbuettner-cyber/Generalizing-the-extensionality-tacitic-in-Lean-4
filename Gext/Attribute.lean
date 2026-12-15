/-
Copyright (c) 2026 Philip Alexander Büttner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Alexander Büttner
-/
module

public import Lean

/-!
# Registration of simp attribute

This file registers a simp attribute `gext_norm` which is used by `gextNormalize`.

## Implementation notes

This simp attribute is registered to create a controlled group of lemmas
instead of calling every possible one.
-/

/-- Simp set of normalizing lemmas used by `Gext.gextNormalize`. -/
register_simp_attr gext_norm

/-- Simp set used by gext for handling inclusions and inequalities. -/
register_simp_attr gext_rel
