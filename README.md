# Generalizing-the-extensionality-tacitic-in-Lean-4

This projects goal was to generalize and expand upon Leans `ext` tactic.

## `gext` behaves similar to `ext` but also works on hypotheses and for example negated equations where `ext`can´t.

Without `gext` a proof could look like this:

```lean
example (f g : Nat → Nat) (h : f ≠ g) :
    ∃ x, f x ≠ g x := by
  rw [Ne] at h 
  rw [funext_iff] at h 
  push Not at h
  obtain ⟨x, h⟩ := h
  use x
```

The `ext` tactic doesn´t suffice for a proof like this as it only works on equations.
In this example it could not recognize the equation nested in a negation.
This projects goal is to achieve an automation of those steps using `gext`

With `gext` the same proof looks like this:

```lean
example (f g : Nat → Nat) (h : f ≠ g) :
    ∃ x, f x ≠ g x := by
  gext at h
  use x
```

## Instalation

Requires Lean `<4.35.0>` and Mathlib `<4.35.0>`

Add the project as a dependency in your `lakefile.toml`:

```toml
[[require]]
name = "gext"
git = "https://github.com/philipalexanderbuettner-cyber/Generalizing-the-extensionality-tacitic-in-Lean-4"
rev = "v4.35.0"
```

Then run `lake update` and `lake build`, and add `import Gext` to your file.

## How to use `gext`

`gext`behaves in a similar way to `ext` but also works on hypotheses.

-`gext` / `gext at ⊢` | both work on the goal

-`gext at h` | works on the chosen hypothesis h 

-`gext x ...` / `gext x y ...` | work on the given target in `...` and `x` and `y` are user assigned variable names

-`gext *` | is the wildcard case and works on all possible locations in a proof.

## Supported cases and limitations

### Supported

- Equations as goals, rewritten with the `ext_iff` lemma of their type, with the new
  variables introduced. One or multiple arguments are possible. (`Set`, `Finset`,
  `Prod`, `ℂ`, `AddMonoidHom`, `LinearMap` and `Subgroup`)

- Hypotheses of the form `a ≠ b` or `¬ a = b`, rewritten and unpacked: for
  `h : f ≠ g`, the result is a variable `x` and `h : ¬ f x = g x`.

- Negated `forAll` statements, such as `h : ¬ ∀ x, f x = g x`, which become an
  existential statement and are unpacked.

- Conjunction goals that contain an equation, such as `P ∧ f = g`: the goal is split,
  and each equation is rewritten and its variables are introduced.

- `gext` also supports inequalities `≤` and subsets `⊆` the inequality or subset is expanded in the following ways:
  s ⊆ t is turned into `∀` x,  x ∈ s → x ∈ t

  f ≤ g is turned into `∀` x, f x ≤ g x

  this works on goals and hypotheses.



### Known limitations

- Only types with an `ext` lemma and a matching `ext_iff` lemma are handled, because the
  rewriting uses the `ext_iff` lemma.

- Conjunctions are split only in goals. In a hypothesis, an existential statement inside a conjunction (`h : P ∧ f ≠ g`) is rewritten but not unpacked.

- Equations below `→`, `∨` or `¬` in a goal are rewritten, but their variables are not introduced.

- Negations are normalized, so `a ≠ b` appears as `¬ a = b` afterwards.

- Rewriting stops after 8 loops.

## License

Released under the Apache 2.0 license. See [LICENSE](LICENSE).