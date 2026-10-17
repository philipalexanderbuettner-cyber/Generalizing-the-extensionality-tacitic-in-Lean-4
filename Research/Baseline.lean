module

import Mathlib

/-!This file is supposed to show different use cases for the
ext tactic especially focusing on three cases

1. Cases where ext works on its own e.g. identifies the relevant components
and reduces the equalit to simpler goals

2.Cases where ext exposes the right goals but requires additional tactics like
simp, rfl or a manual argument.

3.Cases where ext itself doesnt get one far enough and additional steps
like supplying an extensionality lemma, unfolding a definition or reducing the
problem to component-wise equalities

The goal of this is to illustrate the limitations of the ext tactic and identify
what limitations our generalized extend will have to solve.-/


--Group 1: ext works on its own

example (f g : Nat → Nat)
    (h : ∀ x, f x = g x) : f = g := by
  ext x
  exact h x


example (a b : Nat × Nat)
    (h₁ : a.1 = b.1)
    (h₂ : a.2 = b.2) : a = b := by
  ext <;> assumption

example {α : Type} (s t : Set α)
    (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  ext x
  exact h x

--Group 2: ext works but  additional tactics are required

example : (fun x : Nat => x + 0) = (fun x => x) := by
  ext x
  simp

example {α : Type} (s t : Set α) :
    s ∩ t = t ∩ s := by
  ext x
  simp [and_comm]

example (n : Nat) : (n + 0, 1 + 0) = (n, 1) := by
  ext <;> simp


--Group 3: ext needs additional information or manual reduction

-- A custom inductive type
inductive WrappedNat where
  | mk : Nat → WrappedNat

def WrappedNat.value : WrappedNat → Nat
  | .mk n => n

-- Manually establish the extensionality principle
theorem WrappedNat.ext (a b : WrappedNat)
    (h : a.value = b.value) : a = b := by
  cases a with
  | mk x =>
    cases b with
    | mk y =>
      simp [WrappedNat.value] at h
      subst y
      rfl

-- After defining the theorem we can apply it to our proof
example (a b : WrappedNat)
    (h : a.value = b.value) : a = b := by
  exact WrappedNat.ext a b h

--Explicitly unfolding a definition
def wrappedFunction (f : Nat → Nat) : Nat → Nat :=
  fun x => f x

example (f g : Nat → Nat)
    (h : ∀ x, f x = g x) :
    wrappedFunction f = wrappedFunction g := by
  unfold wrappedFunction
  ext x
  exact h x

--Manually reduce pair equality
example (a b : Nat × Nat)
    (h₁ : a.1 = b.1)
    (h₂ : a.2 = b.2) : a = b := by
  apply Prod.ext
  · exact h₁
  · exact h₂

/-!The goal of this project is to create our own tatic gext (generalized extend) that works
in all of these cases.-/
