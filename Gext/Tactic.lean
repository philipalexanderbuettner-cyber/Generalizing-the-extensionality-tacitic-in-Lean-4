import Lean
import Gext.Target
import Gext.Transform


open Lean Meta Elab Tactic

namespace Gext

elab "gext" loc:(Lean.Parser.Tactic.location) : tactic =>
  withMainContext do
    match expandLocation loc with
    | Location.targets targets includeGoal =>
        let ids ← getFVarIds targets
        transform (← ids.mapM (·.getUserName)) includeGoal

    | Location.wildcard =>
        let names := (← getLCtx).foldl (init := #[]) fun acc d =>
          if d.isImplementationDetail then acc
          else acc.push d.userName
        transform names true

end Gext
