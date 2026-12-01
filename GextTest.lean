import Lean
import Gext.Target
import Mathlib
import Gext

attribute [local ext] Complex.ext

open Lean Meta Elab Tactic

namespace Gext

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
  exact h.2 n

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

end Gext
