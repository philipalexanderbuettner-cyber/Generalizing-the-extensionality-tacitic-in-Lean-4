import Lean

open Lean Meta Elab Tactic

namespace Gext

inductive TransformTarget where
  | hypothesis (name : Name)
  | goal

end Gext
