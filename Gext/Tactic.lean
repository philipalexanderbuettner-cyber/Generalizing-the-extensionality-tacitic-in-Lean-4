import Lean
import Gext.Target
import Gext.Transform

open Lean Meta Elab Tactic

namespace Gext

elab "gext" vars:(ppSpace colGt ident)* loc?:(Lean.Parser.Tactic.location)? : tactic =>
  withMainContext do
    match loc? with
    | none =>
        transform #[] true vars
    | some loc =>
        match expandLocation loc with
        | Location.targets targets includeGoal =>
            let ids ← getFVarIds targets
            transform (← ids.mapM (·.getUserName)) includeGoal vars

        | Location.wildcard =>
            let names := (← getLCtx).foldl (init := #[]) fun acc d =>
              if d.isImplementationDetail then acc
              else acc.push d.userName
            transform names true vars
end Gext
