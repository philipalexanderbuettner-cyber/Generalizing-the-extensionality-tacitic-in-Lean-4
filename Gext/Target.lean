import Lean

open Lean Meta Elab Tactic

namespace Gext

inductive TransformTarget where
  | hypothesis (name : Name)
  | goal

def targetExpr? (target : TransformTarget) : TacticM (Option Expr) :=
  withMainContext do
    match target with
    | .hypothesis n =>
        match (← getLCtx).findFromUserName? n with
        | none => return none
        | some d => return some (← instantiateMVars d.type)
    | .goal => return some (← instantiateMVars (← getMainTarget))

def targetLoc (target : TransformTarget) :
    TacticM (TSyntax ``Lean.Parser.Tactic.location) :=
  match target with
  | .hypothesis n => `(Lean.Parser.Tactic.location| at $(mkIdent n):ident)
  | .goal => `(Lean.Parser.Tactic.location| at ⊢)

end Gext
