
import Mathlib

set_option linter.style.emptyLine false
set_option linter.unusedVariables false
set_option linter.style.whitespace false

open Lean Elab Tactic Meta
open TensorProduct

attribute [local ext] Complex.ext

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

def iffApplies (iffName : Name) (ty : Expr) : MetaM Bool :=
  withoutModifyingState do
    let c ← mkConstWithFreshMVarLevels iffName
    let (_, _, body) ← forallMetaTelescopeReducing (← inferType c)
    let some (lhs, _) := body.iff? | return false
    let some (ty', _, _) := lhs.eq? | return false
    isDefEq ty ty'

def extIffCandidates (e : Expr) : MetaM (Array Name) := do
  let names ← collectEqs (fun ty => do
    let mut out : Array Name := #[]
    for thm in ← Lean.Meta.Ext.getExtTheorems ty do
      let iffName := thm.declName.appendAfter "_iff"
      if (← getEnv).contains iffName then
        if ← iffApplies iffName ty then
          out := out.push iffName
    return out) e
  return names.foldl (init := #[]) fun acc n =>
    if acc.contains n then acc else acc.push n

inductive TransformTarget where
  | hypothesis (name : Name)
  | goal


def transformTarget (target : TransformTarget) (fuel : Nat := 8) : TacticM Unit := do
  for _ in [:fuel] do
    if (← getGoals).isEmpty then break

    -- Retrieve the expression and available lemmas
    let result ← withMainContext do
      match target with
      | .hypothesis n =>
          match (← getLCtx).findFromUserName? n with
          | none => return none
          | some decl =>
              let iffs ← extIffCandidates decl.type
              if iffs.isEmpty then return none
              return some (decl.type, iffs)

      | .goal =>
          let target ← instantiateMVars (← getMainTarget)
          let iffs ← extIffCandidates target
          if iffs.isEmpty then return none
          return some (target, iffs)

    let some (before, iffs) := result | break

    -- Convert the lemmas into ids
    let ids := iffs.map mkIdent

    -- Apply the lemmas
    match target with
    | .hypothesis n =>
        evalTactic (← `(tactic| try simp only [$[$ids:ident],*] at $(mkIdent n):ident))

    | .goal =>
        evalTactic (← `(tactic| try simp only [$[$ids:ident],*] at ⊢))

    if (← getGoals).isEmpty then break

    -- check if expression has changed
    let after ← withMainContext do
      match target with
      | .hypothesis n =>
          return ((← getLCtx).findFromUserName? n).map (fun decl => decl.type)

      | .goal =>
          return some (← instantiateMVars (← getMainTarget))

    -- Stop if expression is the same
    match after with
    | some t =>
        if t == before then break
    | none => break

def existsBinderName? (ty : Expr) : Option Name :=
  if ty.isAppOf ``Exists then
    match ty.appArg! with
    | .lam n .. => some n
    | _ => none
  else none

partial def destructExists (n : Name) (fuel : Nat := 8) : TacticM Unit := do
  if fuel == 0 || (← getGoals).isEmpty then return
  let name? ← withMainContext do
    match (← getLCtx).findFromUserName? n with
    | none => return none
    | some d => return existsBinderName? (← instantiateMVars d.type)
  let some w := name? | return
  let x ← withMainContext do
    pure (mkIdent ((← getLCtx).getUnusedName w.eraseMacroScopes))
  evalTactic (← `(tactic| obtain ⟨$x:ident, $(mkIdent n):ident⟩ := $(mkIdent n):ident))
  destructExists n (fuel - 1)

partial def introVars : Nat → TacticM Unit
  | 0 => pure ()
  | fuel + 1 => do
    if (← getGoals).isEmpty then return
    let t ← withMainContext getMainTarget
    if t.isForall then
      let x ← withMainContext do
        pure (mkIdent ((← getLCtx).getUnusedName t.bindingName!.eraseMacroScopes))
      evalTactic (← `(tactic| intro $x:ident))
      introVars fuel
    else if t.isAppOf ``And then
      let rest := (← getGoals).tail
      let gs ← (← getMainGoal).apply (mkConst ``And.intro)
      let mut out : List MVarId := []
      for g in gs do
        setGoals [g]
        introVars fuel
        out := out ++ (← getGoals)
      setGoals (out ++ rest)

def transform (names : Array Name) (goal : Bool) : TacticM Unit := do
  -- snapshot BEFORE any rewriting
  let before ← names.mapM fun n => withMainContext do
    return ((← getLCtx).findFromUserName? n).map (·.type)
  let wasEq ← withMainContext do
    return (← getMainTarget).isEq

  -- rewrite inequalities
  for n in names do
    evalTactic (← `(tactic| try simp only [ne_eq] at $(mkIdent n):ident))

  -- transform selected hypotheses
  for n in names do
    transformTarget (.hypothesis n)

  -- transform the goal
  if goal then
    transformTarget .goal

  for n in names do
    evalTactic (← `(tactic| try set_option push_neg.use_distrib true in
      push Not at $(mkIdent n):ident))

  -- post-processing
  if (← getGoals).isEmpty then return
  for (n, b) in names.zip before do
    let now ← withMainContext do
      return ((← getLCtx).findFromUserName? n).map (·.type)
    if now != b then destructExists n
  if goal && wasEq then introVars 8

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


--Quick examples for on the fly testing of gext
example (f g : Nat → Nat) (h : f ≠ g) :
    ∃ x, f x ≠ g x := by
  gext at h
  use x

example (s t : Set Nat) (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  gext at ⊢
  exact h x

example (s t : Set Nat) (h : s ≠ t) : ∃ x, ¬ (x ∈ s ↔ x ∈ t) := by
  gext at h
  exact ⟨x, by tauto⟩

example (n₁ n₂ m₁ m₂ : Nat) (h₁ : n₁ = n₂) (h₂ : m₁ = m₂) :
    (n₁, m₁) = (n₂, m₂) := by
  gext at ⊢
  · exact h₁
  · exact h₂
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

/-- these examples are genrated by ai to test the tactic. the last one failed
in a previous iteration but compiles now -/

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

-- new examples by xavier

example {α β γ : Type*} {f g : α → β → γ} (h : f ≠ g) : False := by
  gext at h
  sorry

example {α : Type*} {s t : Set α} (h : s ≠ t) : False := by
  gext at h
  sorry

example {z w : ℂ} (h : z ≠ w) : False := by
  gext at h
  rcases h with h | h
  · sorry
  · sorry

example {M N : Type*} [AddMonoid M] [AddMonoid N] {f g : M →+ N} (h : f ≠ g) : False := by
  gext at h
  sorry

example {a b : Unit} (h : a ≠ b) : False := by
  gext at h
  simp at h

-- rewritten versions with a second hypothesis, now finished by hand

example {α β γ : Type*} {f g : α → β → γ} (h : f ≠ g)
    (h' : ∀ a b, f a b = g a b) : False := by
  gext at h
  exact h (h' x x_1)

example {α : Type*} {s t : Set α} (h : s ≠ t)
    (h' : ∀ x, x ∈ s ↔ x ∈ t) : False := by
  gext at h
  have := h' x
  tauto

example {z w : ℂ} (h : z ≠ w)
    (h' : z.re = w.re ∧ z.im = w.im) : False := by
  gext at h
  rcases h with h | h
  · exact h h'.1
  · exact h h'.2

example {M N : Type*} [AddMonoid M] [AddMonoid N] {f g : M →+ N} (h : f ≠ g)
    (h' : ∀ x, f x = g x) : False := by
  gext at h
  exact h (h' x)

example (f g : Nat → Nat) :
    (∀ x, f x = g x) → f = g := by
  intro h
  gext at ⊢
  exact h x
