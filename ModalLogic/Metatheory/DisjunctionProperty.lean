/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen

# The Disjunction Property Fails for K

This file proves that modal logic K does **not** have the **disjunction property**.

## Background

The **disjunction property** (DP) for a logic L states:

> If `⊢L (φ ∨ ψ)`, then `⊢L φ` or `⊢L ψ`.

This property is characteristic of intuitionistic logic (where it holds), but
fails for classical logic and for the modal logic K.

## Counterexample

The law of excluded middle `p ∨ ¬p` is provable in K (as in classical logic),
but neither `p` nor `¬p` is provable. This gives a concrete counterexample:

- `⊢K (p ∨ ¬p)` — provable (in fact, `p ∨ ¬p` unfolds to `¬p → ¬p`, which is `identity`)
- `¬(⊢K p)` — by soundness, `p` would have to be valid in all frames, but
  a one-world frame with `p` false refutes it
- `¬(⊢K ¬p)` — similarly, `¬p` fails in a one-world frame with `p` true

## Main Results

- `lem_provable_K` : `⊢K (p ∨ ¬p)` (excluded middle is a theorem of K)
- `var_not_provable` : `¬(⊢K p)` (a bare variable is not a theorem)
- `neg_var_not_provable` : `¬(⊢K ¬p)` (the negation of a variable is not a theorem)
- `K_no_disjunction_property` : K does not have the disjunction property

## References

- Blackburn, de Rijke, Venema. *Modal Logic*. Cambridge University Press, 2001.
-/

import ModalLogic.Metatheory.Overview

open Modal
open BasicModal
open BasicModal.ProofK

/-!
## § 1. The Disjunction Property
-/

/--
**Disjunction property**: A logic (given by axiom set AX) has the disjunction
property if whenever `AX ⊢K (φ ∨ ψ)`, either `AX ⊢K φ` or `AX ⊢K ψ`.
-/
def DisjunctionProperty (AX : Ctx) : Prop :=
  ∀ φ ψ : Form, ProofK AX (φ ⋎ ψ) → ProofK AX φ ∨ ProofK AX ψ

/-!
## § 2. Excluded Middle is Provable in K
-/

/--
**Law of excluded middle**: `⊢K (p ∨ ¬p)` for any propositional variable p.

Since `p ∨ ¬p` unfolds to `¬p → ¬p` (by the definition of disjunction as
`∼φ → ψ`), this is just the identity `¬p → ¬p`.
-/
theorem lem_provable_K : ∅ ⊢K (Form.var 0 ⋎ ∼(Form.var 0)) :=
  identity

/-!
## § 3. Neither p nor ¬p is Provable
-/

/-
**A propositional variable is not a K-theorem**: `¬(⊢K p)`.

Proof: By soundness, `⊢K p` would imply `p` is valid in all frames.
But in a one-world frame where `p` is false, `p` fails.
-/
theorem var_not_provable : ¬(∅ ⊢K Form.var 0) := by
  intro h;
  have := @soundness ∅ ( Form.var 0 ) h;
  specialize this ( Frame.mk ( Fin 2 ) ( fun _ _ => True ) ) ( fun _ _ => False ) ; simp_all +decide [ forces ]

/-
**The negation of a variable is not a K-theorem**: `¬(⊢K ¬p)`.

Proof: By soundness, `⊢K ¬p` would imply `¬p` is valid in all frames.
But in a one-world frame where `p` is true, `¬p` fails (since `¬p = p → ⊥`).
-/
theorem neg_var_not_provable : ¬(∅ ⊢K ∼(Form.var 0)) := by
  intro h;
  have := @soundness;
  specialize this _ _ h;
  convert this ( Frame.mk ( Fin 1 ) ( fun _ _ => True ) ) ( fun _ _ => True ) _ ( Fin.mk 0 ( by decide ) ) using 1;
  · simp +decide [ forces ];
  · aesop

/-!
## § 4. K Does Not Have the Disjunction Property
-/

/--
**K lacks the disjunction property**: There exist formulas φ, ψ such that
`⊢K (φ ∨ ψ)` but neither `⊢K φ` nor `⊢K ψ`.

The counterexample is the law of excluded middle: `⊢K (p ∨ ¬p)` but
`¬(⊢K p)` and `¬(⊢K ¬p)`.
-/
theorem K_no_disjunction_property : ¬ DisjunctionProperty ∅ := by
  intro hdp
  have hem := lem_provable_K
  have := hdp _ _ hem
  rcases this with h | h
  · exact var_not_provable h
  · exact neg_var_not_provable h