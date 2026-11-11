
import Mathlib

set_option linter.style.emptyLine false
set_option linter.unusedVariables false
set_option linter.style.whitespace false

open Lean Elab Tactic Meta


partial def collectEqs {α : Type} (k : Expr → MetaM (Array α)) (e : Expr) :
    MetaM (Array α) := do
  let e ← instantiateMVars e
  let here ← match e.eq? with
    | some (ty, _, _) => k ty
    | none => pure #[]
  let below ← match e with
    | .app f x => do
        pure ((← collectEqs k f) ++ (← collectEqs k x))
    | .lam n t b bi => do
        let ta ← collectEqs k t
        let ba ← withLocalDecl n bi t fun x => collectEqs k (b.instantiate1 x)
        pure (ta ++ ba)
    | .forallE n t b bi => do
        let ta ← collectEqs k t
        let ba ← withLocalDecl n bi t fun x => collectEqs k (b.instantiate1 x)
        pure (ta ++ ba)
    | .letE n t v b _ => do
        let ta ← collectEqs k t
        let va ← collectEqs k v
        let ba ← withLetDecl n t v fun x => collectEqs k (b.instantiate1 x)
        pure (ta ++ va ++ ba)
    | .mdata _ e => collectEqs k e
    | .proj _ _ e => collectEqs k e
    | _ => pure #[]
  return here ++ below

def extIffCandidates (e : Expr) : MetaM (Array Name) := do
  let names ← collectEqs (fun ty => do
    let mut out : Array Name := #[]
    for thm in ← Lean.Meta.Ext.getExtTheorems ty do
      let iffName := thm.declName.appendAfter "_iff"
      if (← getEnv).contains iffName then
        out := out.push iffName
    return out) e
    return names.foldl (init := #[]) fun acc n =>
    if acc.contains n then acc else acc.push n

def transformHyp (n : Name) (fuel : Nat := 8) : TacticM Unit := do
  for _ in [:fuel] do
    if (← getGoals).isEmpty then break
    --read type as before and apply extIffCandidates to it
    let some (before, iffs) ← withMainContext do
        let some decl := (← getLCtx).findFromUserName? n | return none
        let iffs ← extIffCandidates decl.type
        return if iffs.isEmpty then none else some (decl.type, iffs)
      | break
    --rewrite with all iff lemmas
    let ids := iffs.map mkIdent
    evalTactic (← `(tactic| try simp only [$[$ids:ident],*] at $(mkIdent n):ident))
    if (← getGoals).isEmpty then break
    --read again with new main goal context
    let after ← withMainContext do
      return ((← getLCtx).findFromUserName? n).map (fun decl => decl.type)
    match after with
    | some t => if t == before then break
    | none => break

def transformGoal : TacticM Unit := do
  evalTactic (← `(tactic| try ext))

def transform (names : Array Name) (goal : Bool) : TacticM Unit := do
  for n in names do
    evalTactic (← `(tactic| try simp only [ne_eq] at $(mkIdent n):ident))
  for n in names do
    transformHyp n
  if goal then transformGoal
  for n in names do
    evalTactic (← `(tactic| try push Not at $(mkIdent n):ident))

elab "gext" loc:(Lean.Parser.Tactic.location) : tactic => withMainContext do
  match expandLocation loc with
  | Location.targets targets includeGoal =>
      let ids ← getFVarIds targets
      transform (← ids.mapM (·.getUserName)) includeGoal
  | Location.wildcard =>
      let names := (← getLCtx).foldl (init := #[]) fun acc d =>
        if d.isImplementationDetail then acc else acc.push d.userName
      transform names true


--Quick examples for on the fly testing of gext
example (f g : Nat → Nat) (h : f ≠ g) :
    ∃ x, f x ≠ g x := by
  gext at h
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx⟩

example (s t : Set Nat) (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  gext at ⊢
  exact h _

example (s t : Set Nat) (h : s ≠ t) : ∃ x, ¬ (x ∈ s ↔ x ∈ t) := by
  gext at h
  obtain ⟨x, hx⟩ := h
  exact ⟨x, by tauto⟩

example (n₁ n₂ m₁ m₂ : Nat) (h₁ : n₁ = n₂) (h₂ : m₁ = m₂) :
    (n₁, m₁) = (n₂, m₂) := by
  gext at ⊢ <;> simp_all

example (f g : Nat → Nat) (h : f = g) : True := by
  gext at h
  trivial

example (f g : Nat → Nat)
    (h : ¬ ∀ x, f x = g x) : True := by
  gext at h
  trivial

example (h : ∀ s t : Set Nat, s ≠ t → s ⊆ t) : True := by
  gext at h
  trivial

/--these examples are genrated by ai to test the tactic. the last one failed
in a previous iteration but compiles now-/

example (A B : Set ℕ) (hAB : ∀ x, x ∈ A ↔ x ∈ B)
    (h : ∀ s t : Set ℕ, s = t → 0 ∈ s → 0 ∈ t) (h0 : 0 ∈ A) : 0 ∈ B := by
  gext at h
  exact h A B hAB h0

example (f g : ℕ → ℕ) (s t : Set ℕ)
    (hfg : ∀ x, f x = g x) (hst : ∀ x, x ∈ s ↔ x ∈ t)
    (h : ∀ (f' g' : ℕ → ℕ) (s' t' : Set ℕ),
      f' = g' → s' = t' → f' 0 = g' 0 ∧ (0 ∈ s' ↔ 0 ∈ t')) :
    f 0 = g 0 ∧ (0 ∈ s ↔ 0 ∈ t) := by
  gext at h
  exact h f g s t hfg hst

@[ext] structure Pt where
  x : ℕ
  y : ℕ → ℕ

example (p q : Pt) (h : p = q) (n : ℕ) : p.y n = q.y n := by
  gext at h
  obtain ⟨_, h2⟩ := h
  exact h2 n
