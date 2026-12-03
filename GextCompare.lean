import Gext
import Mathlib

/-!
This files job is to serve as a comparison between ext and gext.
the goal is to see what ext can handle and what gext can and to further
expand gext based on results.
-/

/-! AI was used to create this file as to save time on writing out examples and comparisons by hand.
It is to my specifications and was checked by myself. The AI used for this is Claude Sonnet 5.5 -/

attribute [local ext] Complex.ext


namespace GextCompare

-- functions with one argument
example (f g : ℕ → ℕ) (h : ∀ x, f x = g x) : f = g := by
  ext x
  exact h x

example (f g : ℕ → ℕ) (h : ∀ x, f x = g x) : f = g := by
  gext at ⊢
  exact h _

-- functions with two arguments
example (f g : ℕ → ℕ → ℕ) (h : ∀ x y, f x y = g x y) : f = g := by
  ext x y
  exact h x y

example (f g : ℕ → ℕ → ℕ) (h : ∀ x y, f x y = g x y) : f = g := by
  gext at ⊢
  exact h _ _

-- Set
example (s t : Set ℕ) (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  ext x
  exact h x

example (s t : Set ℕ) (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  gext at ⊢
  exact h _

-- Finset
example (s t : Finset ℕ) (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  ext x
  exact h x

example (s t : Finset ℕ) (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  gext at ⊢
  exact h _

-- two goals
example (a b c d : ℕ) (h1 : a = c) (h2 : b = d) : (a, b) = (c, d) := by
  ext
  · exact h1
  · exact h2

example (a b c d : ℕ) (h1 : a = c) (h2 : b = d) : (a, b) = (c, d) := by
  gext at ⊢
  · exact h1
  · exact h2

-- complex numbers
example (z w : ℂ) (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w :=
  Complex.ext h1 h2
example (z w : ℂ) (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  gext at ⊢
  · exact h1
  · exact h2

-- AddMonoidHom
example (f g : ℕ →+ ℕ) (h : ∀ x, f x = g x) : f = g := by
  ext x
  exact h x

example (f g : ℕ →+ ℕ) (h : ∀ x, f x = g x) : f = g := by
  gext x at ⊢
  exact h x

-- LinearMap
example (f g : ℝ →ₗ[ℝ] ℝ) (h : ∀ x, f x = g x) : f = g := by
  ext x
  exact h x

example (f g : ℝ →ₗ[ℝ] ℝ) (h : ∀ x, f x = g x) : f = g := by
  gext at ⊢
  exact h _

-- Subgroup
example {G : Type*} [Group G] (H K : Subgroup G) (h : ∀ x, x ∈ H ↔ x ∈ K) : H = K := by
  ext x
  exact h x

example {G : Type*} [Group G] (H K : Subgroup G) (h : ∀ x, x ∈ H ↔ x ∈ K) : H = K := by
  gext at ⊢
  exact h _


-- negated equalities
example (f g : ℕ → ℕ) (h : f ≠ g) (h2 : ∀ x, f x = g x) : False := by
  apply h
  ext x
  exact h2 x

example (f g : ℕ → ℕ) (h : f ≠ g) (h2 : ∀ x, f x = g x) : False := by
  gext at h
  exact h (h2 _)

-- two arguments
example (f g : ℕ → ℕ → ℕ) (h : f ≠ g) (h2 : ∀ x y, f x y = g x y) : False := by
  apply h
  ext x y
  exact h2 x y

example (f g : ℕ → ℕ → ℕ) (h : f ≠ g) (h2 : ∀ x y, f x y = g x y) : False := by
  gext at h
  exact h (h2 _ _)

-- Set
example (s t : Set ℕ) (h : s ≠ t) (h2 : ∀ x, x ∈ s ↔ x ∈ t) : False := by
  apply h
  ext x
  exact h2 x

example (s t : Set ℕ) (h : s ≠ t) (h2 : ∀ x, x ∈ s ↔ x ∈ t) : False := by
  gext at h
  have := h2 x
  tauto

-- complex numbers
example (z w : ℂ) (h : z ≠ w) (h1 : z.re = w.re) (h2 : z.im = w.im) : False :=
  h (Complex.ext h1 h2)

example (z w : ℂ) (h : z ≠ w) (h1 : z.re = w.re) (h2 : z.im = w.im) : False := by
  gext at h
  rcases h with h | h
  · exact h h1
  · exact h h2

-- AddMonoidHom
example (f g : ℕ →+ ℕ) (h : f ≠ g) (h2 : ∀ x, f x = g x) : False := by
  apply h
  ext x
  exact h2 x

example (f g : ℕ →+ ℕ) (h : f ≠ g) (h2 : ∀ x, f x = g x) : False := by
  gext at h
  exact h (h2 _)

-- Unit
example (a b : Unit) (h : a ≠ b) : False := by
  apply h
  ext

example (a b : Unit) (h : a ≠ b) : False := by
  gext at h
  trace_state
  sorry

-- negated universal
example (f g : ℕ → ℕ) (h : ¬ ∀ x, f x = g x) (h2 : f = g) : False := by
  exact h
  (fun x => by rw [h2])

example (f g : ℕ → ℕ) (h : ¬ ∀ x, f x = g x) (h2 : f = g) : False := by
  gext at h
  trace_state
  sorry

-- eqation as a part of a conjunction
example (f g : ℕ → ℕ) (P : Prop) (hP : P) (h : ∀ x, f x = g x) : P ∧ f = g := by
  refine ⟨hP, ?_⟩
  ext x
  exact h x

example (f g : ℕ → ℕ) (P : Prop) (hP : P) (h : ∀ x, f x = g x) : P ∧ f = g := by
  gext at ⊢
  trace_state
  sorry

-- two different ext types in one hypothesis
example (f g : ℕ → ℕ) (s t : Set ℕ) (h : f = g ∧ s = t) : f 0 = g 0 := by
  rw [h.1]

example (f g : ℕ → ℕ) (s t : Set ℕ) (h : f = g ∧ s = t) : f 0 = g 0 := by
  gext at h
  exact h.1 0

-- equation under a binder in a hypothesis
example (F : ℕ → ℕ → ℕ) (G : ℕ → ℕ → ℕ) (h : ∀ n, F n = G n) (n x : ℕ) :
    F n x = G n x := by
  rw [h n]
example (F : ℕ → ℕ → ℕ) (G : ℕ → ℕ → ℕ) (h : ∀ n, F n = G n) (n x : ℕ) :
    F n x = G n x := by
  gext at h
  exact h n x



@[ext] structure Wrap where
  f : ℕ → ℕ

example (a b : Wrap) (h : a ≠ b) (h2 : ∀ x, a.f x = b.f x) : False := by
  apply h
  ext x
  exact h2 x

example (a b : Wrap) (h : a ≠ b) (h2 : ∀ x, a.f x = b.f x) : False := by
  gext at h
  trace_state
  exact h (h2 _)

example (a b : Wrap) (h2 : ∀ x, a.f x = b.f x) : a = b := by
  ext x
  exact h2 x

example (a b : Wrap) (h2 : ∀ x, a.f x = b.f x) : a = b := by
  gext at ⊢
  exact h2 _

-- equals empty set
example (s : Set ℕ) (h : ∀ x, x ∉ s) : s = ∅ := by
  gext at ⊢
  trace_state
  sorry

-- set is not empty
example (s : Set ℕ) (h : s ≠ ∅) : ∃ x, x ∈ s := by
  gext at h
  trace_state
  sorry

example (s t : Set ℕ) (h : s ⊆ t) : ∀ x, x ∈ s → x ∈ t := by
  gext at h
  trace_state
  exact h

example (a b : ℕ) (h : a ≤ b) : a ≤ b := by
  gext at h
  trace_state
  exact h

example (f g : ℕ → ℕ → ℕ) (h : ∀ x y, f x y = g x y) : f = g := by
  gext x y
  exact h x y

-- one equation plus a side condition: two goals
example (f g : ℕ → ℕ) (P : Prop) (hP : P) (h : ∀ x, f x = g x) : P ∧ f = g := by
  gext
  · exact hP
  · exact h _

-- two equations: names reset per branch
example (f g : ℕ → ℕ) (s t : Set ℕ) (h1 : ∀ x, f x = g x) (h2 : ∀ x, x ∈ s ↔ x ∈ t) :
    f = g ∧ s = t := by
  gext x
  · exact h1 x
  · exact h2 x

-- nested conjunction
example (f g : ℕ → ℕ) (P Q : Prop) (hP : P) (hQ : Q) (h : ∀ x, f x = g x) :
    P ∧ (Q ∧ f = g) := by
  gext
  · exact hP
  · exact hQ
  · exact h _

-- no equation: old behavior, one goal, nothing split
example (P Q : Prop) (hP : P) (hQ : Q) : P ∧ Q := by
  gext
  exact ⟨hP, hQ⟩

end GextCompare
