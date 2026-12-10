/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen

# The Disjunction Property Fails for Normal Modal Logics

This file proves that **no consistent normal modal logic** in the modal cube has
the **disjunction property**.

## Background

The **disjunction property** (DP) for a logic L states:

> If `⊢L (φ ∨ ψ)`, then `⊢L φ` or `⊢L ψ`.

This property is characteristic of intuitionistic logic (where it holds), but
fails for classical logic and for all normal modal logics.

## Counterexample

The law of excluded middle `p ∨ ¬p` is provable in every normal modal logic
(it unfolds to `¬p → ¬p`, which is the identity — a purely propositional
tautology), but neither `p` nor `¬p` is provable (by soundness, using the
one-element frame with appropriate valuation).

## Main Results

### For K (the base case)

- `lem_provable_K` : `⊢K (p ∨ ¬p)` (excluded middle is a theorem of K)
- `var_not_provable` : `¬(⊢K p)` (a bare variable is not a theorem)
- `neg_var_not_provable` : `¬(⊢K ¬p)` (the negation of a variable is not a theorem)
- `K_no_disjunction_property` : K does not have the disjunction property

### General results

- `DP_fails_of_valid_in_unit_frame` : DP fails for any axiom set whose axioms
  are all valid in the one-element frame (covers all cube logics)
- `T_no_DP`, `S4_no_DP`, `S5_no_DP`, `KD_no_DP`, `KB_no_DP`, `K4_no_DP`,
  `K5_no_DP`, `KTB_no_DP`, `KB4_no_DP`, `KD5_no_DP`, `KD45_no_DP`,
  `KDB_no_DP`, `KD4_no_DP`, `K45_no_DP`, `KB5_no_DP` :
  DP fails for all 15 remaining cube logics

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

/--
Excluded middle is provable in **any** normal modal logic, since it is
a propositional tautology (identity `¬p → ¬p`).
-/
theorem lem_provable (AX : Ctx) : AX ⊢K (Form.var 0 ⋎ ∼(Form.var 0)) :=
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
  specialize this ( Frame.mk ( Fin 2 ) ( fun _ _ => True ) ) ( fun _ _ => False ) ; simp_all [ forces ]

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

/-!
## § 5. General Framework: DP Fails for All Cube Logics

The proof that DP fails generalises uniformly to all 16 axiom systems
of the modal cube (15 distinct logics). The key observation is that every axiom schema in the
cube ({T, B, 4, D, 5}) is valid in the **one-element frame**
`⟨Fin 1, fun _ _ => True⟩` under **any** valuation. Since this frame has
exactly one world, we can set `var 0` to false (showing `var 0` is not provable)
or to true (showing `¬(var 0)` is not provable).
-/

private def oneFrame : Frame.{0} := ⟨Fin 1, fun _ _ => True⟩
private def w₀ : Fin 1 := 0

/--
**DP fails for any axiom set valid in the one-element frame**: if every axiom
in AX is valid in the one-element frame under all valuations, then
AX does not have the disjunction property.

This covers all 16 axiom systems of the cube (15 logics), since the T, B, 4, D,
and 5 axiom schemas are all valid in this frame.
-/
theorem DP_fails_of_valid_in_unit_frame (AX : Ctx)
    (hvalid : ∀ ax ∈ AX, ∀ (v : ℕ → Fin 1 → Prop) (x : Fin 1),
      forces oneFrame v x ax) :
    ¬ DisjunctionProperty AX := by
  intro hdp
  have hem := lem_provable AX
  rcases hdp _ _ hem with h | h
  · -- AX ⊢K (var 0): contradicts soundness + all-false valuation
    have hsound := soundness AX _ h oneFrame (fun _ _ => False)
      (fun ax x hax => hvalid ax hax _ x) w₀
    exact hsound
  · -- AX ⊢K ¬(var 0): contradicts soundness + all-true valuation
    have hsound := soundness AX _ h oneFrame (fun _ _ => True)
      (fun ax x hax => hvalid ax hax _ x) w₀
    exact hsound trivial

/-!
### Helper: Each axiom schema is valid in the one-element frame.
-/

private lemma T_valid_one (ψ : Form) (v : ℕ → Fin 1 → Prop) (x : Fin 1) :
    forces oneFrame v x (□ψ ⊃ ψ) :=
  fun h => h x trivial

private lemma B_valid_one (ψ : Form) (v : ℕ → Fin 1 → Prop) (x : Fin 1) :
    forces oneFrame v x (ψ ⊃ □(◇ψ)) := by
  intro hψ y _
  show ¬ (∀ w, oneFrame.rel y w → ¬ forces oneFrame v w ψ)
  intro hn
  have hx : x = y := Fin.ext (by omega)
  exact hn x trivial (hx ▸ hψ)

private lemma four_valid_one (ψ : Form) (v : ℕ → Fin 1 → Prop) (x : Fin 1) :
    forces oneFrame v x (□ψ ⊃ □(□ψ)) := by
  intro h y _ z _; exact h z trivial

private lemma D_valid_one (ψ : Form) (v : ℕ → Fin 1 → Prop) (x : Fin 1) :
    forces oneFrame v x (□ψ ⊃ ◇ψ) := by
  intro h
  show ¬ (∀ w, oneFrame.rel x w → ¬ forces oneFrame v w ψ)
  intro hn; exact hn x trivial (h x trivial)

private lemma five_valid_one (ψ : Form) (v : ℕ → Fin 1 → Prop) (x : Fin 1) :
    forces oneFrame v x (◇ψ ⊃ □(◇ψ)) := by
  intro h y _
  have : x = y := Fin.ext (by omega)
  exact this ▸ h

/-!
## § 6. DP Fails for Every Logic in the Modal Cube

Each cube logic uses axioms drawn from {T, B, 4, D, 5}, all of which are
valid in the one-element frame. We derive each result from the general
theorem `DP_fails_of_valid_in_unit_frame`.
-/

private lemma all_cube_axioms_valid :
    ∀ ax ∈ (TAxioms ∪ KBAxioms ∪ K4Axioms ∪ KDAxioms ∪ K5Axioms),
    ∀ (v : ℕ → Fin 1 → Prop) (x : Fin 1), forces oneFrame v x ax := by
  intro ax hax v x
  simp only [Set.mem_union] at hax
  rcases hax with (((⟨ψ, rfl⟩ | ⟨ψ, rfl⟩) | ⟨ψ, rfl⟩) | ⟨ψ, rfl⟩) | ⟨ψ, rfl⟩
  · exact T_valid_one ψ v x
  · exact B_valid_one ψ v x
  · exact four_valid_one ψ v x
  · exact D_valid_one ψ v x
  · exact five_valid_one ψ v x

private lemma dp_fails_cube (AX : Ctx)
    (h : AX ⊆ TAxioms ∪ KBAxioms ∪ K4Axioms ∪ KDAxioms ∪ K5Axioms) :
    ¬ DisjunctionProperty AX :=
  DP_fails_of_valid_in_unit_frame AX (fun ax hax => all_cube_axioms_valid ax (h hax))

/-- **T (= KT) does not have the disjunction property.** -/
theorem T_no_DP : ¬ DisjunctionProperty TAxioms :=
  dp_fails_cube _ (Set.subset_union_left.trans Set.subset_union_left |>.trans Set.subset_union_left |>.trans Set.subset_union_left)

/-- **S4 (= KT4) does not have the disjunction property.** -/
theorem S4_no_DP : ¬ DisjunctionProperty S4Axioms :=
  dp_fails_cube _ (by intro ax hax; simp only [S4Axioms, Set.mem_union] at hax; rcases hax with h | h; left; left; left; left; exact h; left; left; right; exact h)

/-- **S5 (= KT5) does not have the disjunction property.** -/
theorem S5_no_DP : ¬ DisjunctionProperty S5Axioms :=
  dp_fails_cube _ (by intro ax hax; simp only [S5Axioms, Set.mem_union] at hax; rcases hax with h | h; left; left; left; left; exact h; right; exact h)

/-- **KD does not have the disjunction property.** -/
theorem KD_no_DP : ¬ DisjunctionProperty KDAxioms :=
  dp_fails_cube _ (by intro ax hax; left; right; exact hax)

/-- **KB does not have the disjunction property.** -/
theorem KB_no_DP : ¬ DisjunctionProperty KBAxioms :=
  dp_fails_cube _ (by intro ax hax; left; left; left; right; exact hax)

/-- **K4 does not have the disjunction property.** -/
theorem K4_no_DP : ¬ DisjunctionProperty K4Axioms :=
  dp_fails_cube _ (by intro ax hax; left; left; right; exact hax)

/-- **K5 does not have the disjunction property.** -/
theorem K5_no_DP : ¬ DisjunctionProperty K5Axioms :=
  dp_fails_cube _ (by intro ax hax; right; exact hax)

/-- **KTB does not have the disjunction property.** -/
theorem KTB_no_DP : ¬ DisjunctionProperty KTBAxioms :=
  dp_fails_cube _ (by intro ax hax; rcases hax with h | h; left; left; left; left; exact h; left; left; left; right; exact h)

/-- **KB4 does not have the disjunction property.** -/
theorem KB4_no_DP : ¬ DisjunctionProperty KB4Axioms :=
  dp_fails_cube _ (by intro ax hax; rcases hax with h | h; left; left; left; right; exact h; left; left; right; exact h)

/-- **KD5 does not have the disjunction property.** -/
theorem KD5_no_DP : ¬ DisjunctionProperty KD5Axioms :=
  dp_fails_cube _ (by intro ax hax; rcases hax with h | h; left; right; exact h; right; exact h)

/-- **KD45 does not have the disjunction property.** -/
theorem KD45_no_DP : ¬ DisjunctionProperty KD45Axioms :=
  dp_fails_cube _ (by intro ax hax; rcases hax with (h | h) | h; left; right; exact h; left; left; right; exact h; right; exact h)

/-- **KDB does not have the disjunction property.** -/
theorem KDB_no_DP : ¬ DisjunctionProperty KDBAxioms :=
  dp_fails_cube _ (by intro ax hax; rcases hax with h | h; left; right; exact h; left; left; left; right; exact h)

/-- **KD4 does not have the disjunction property.** -/
theorem KD4_no_DP : ¬ DisjunctionProperty KD4Axioms :=
  dp_fails_cube _ (by intro ax hax; rcases hax with h | h; left; right; exact h; left; left; right; exact h)

/-- **K45 does not have the disjunction property.** -/
theorem K45_no_DP : ¬ DisjunctionProperty K45Axioms :=
  dp_fails_cube _ (by intro ax hax; rcases hax with h | h; left; left; right; exact h; right; exact h)

/-- **KB5 does not have the disjunction property.** -/
theorem KB5_no_DP : ¬ DisjunctionProperty KB5Axioms :=
  dp_fails_cube _ (by intro ax hax; rcases hax with h | h; left; left; left; right; exact h; right; exact h)
