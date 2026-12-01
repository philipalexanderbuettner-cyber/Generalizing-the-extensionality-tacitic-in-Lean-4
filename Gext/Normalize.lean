import Lean
import Mathlib
import Gext.Attribute
import Gext.Target

open Lean Meta Elab Tactic

namespace Gext

attribute [gext_norm] ne_eq not_forall not_exists not_and_or not_or not_not not_imp not_iff

def gextNormalize (target : TransformTarget) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let loc ← targetLoc target
  try evalTactic (← `(tactic| simp only [gext_norm] $loc:location))
  catch _ => pure ()

end Gext
