/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen

# The Deduction Theorem for Modal Logic

This file formalizes the **deduction theorem** for modal logic K, including both its
restricted (valid) form and a formal counterexample showing why the unrestricted
version fails.

## Background

The **deduction theorem** in classical propositional logic states:

  `Γ ∪ {φ} ⊢ ψ  ↔  Γ ⊢ φ → ψ`

In modal logic K with unrestricted necessitation, the forward direction **fails**.
The problem is the necessitation rule: from `Γ ∪ {φ} ⊢ ψ` we can derive
`Γ ∪ {φ} ⊢ □ψ` via `nec`, but there is no way to derive `Γ ⊢ φ → □ψ` in general.

Concretely, `{p} ⊢K □p` (by `nec (hyp ...)`) but `∅ ⊢K p → □p` would make
`p → □p` a theorem of K, which is semantically false (it fails in frames where
a world sees another world with a different valuation).

## Main Results

1. **`deduction_noNec`**: The deduction theorem holds for `ProofK_noNec`
   (the necessitation-free fragment):
   `ProofK_noNec (Γ ∪ {φ}) ψ → ProofK_noNec Γ (φ → ψ)`

2. **`conv_deduction_noNec`**: The converse direction (unconditional):
   `ProofK_noNec Γ (φ → ψ) → ProofK_noNec (Γ ∪ {φ}) ψ`

3. **`deduction_iff_noNec`**: The biconditional combining both directions.

4. **`deduction_theorem_fails`**: A formal proof that the unrestricted deduction
   theorem is false for `ProofK` (with unrestricted necessitation), demonstrated
   via a semantic countermodel.

## References

- Blackburn, de Rijke, Venema, *Modal Logic*, §1.4
- Hughes & Cresswell, *A New Introduction to Modal Logic*, Ch. 1
-/

import ModalLogic.Semantics.LocalConsequence

namespace Modal
open Modal
open BasicModal

variable {Γ Δ : Ctx} {φ ψ χ : Form}

------------------------------------------------------------------------------
-- § 1. Structural Lemmas for ProofK_noNec
------------------------------------------------------------------------------

/--
**Weakening for ProofK_noNec**: Derivability is monotone with respect to contexts.
-/
theorem ProofK_noNec.weakening (hsub : ∀ ⦃a⦄, a ∈ Γ → a ∈ Δ)
    (h : ProofK_noNec Γ φ) : ProofK_noNec Δ φ := by
  induction h with
  | hyp hmem => exact ProofK_noNec.hyp (hsub hmem)
  | pl1 => exact ProofK_noNec.pl1
  | pl2 => exact ProofK_noNec.pl2
  | pl3 => exact ProofK_noNec.pl3
  | pl4 => exact ProofK_noNec.pl4
  | pl5 => exact ProofK_noNec.pl5
  | pl6 => exact ProofK_noNec.pl6
  | kdist => exact ProofK_noNec.kdist
  | mp _ _ ih1 ih2 => exact ProofK_noNec.mp ih1 ih2

/--
**Identity for ProofK_noNec**: φ → φ is provable.
-/
theorem ProofK_noNec.identity : ProofK_noNec Γ (φ ⊃ φ) := by
  have h1 : ProofK_noNec Γ ((φ ⊃ ((φ ⊃ φ) ⊃ φ)) ⊃ ((φ ⊃ (φ ⊃ φ)) ⊃ (φ ⊃ φ))) :=
    ProofK_noNec.pl2
  have h2 : ProofK_noNec Γ (φ ⊃ ((φ ⊃ φ) ⊃ φ)) := ProofK_noNec.pl1
  have h3 := ProofK_noNec.mp h1 h2
  have h4 : ProofK_noNec Γ (φ ⊃ (φ ⊃ φ)) := ProofK_noNec.pl1
  exact ProofK_noNec.mp h3 h4

/--
**Weaken by insertion for ProofK_noNec**: Adding an extra hypothesis.
-/
theorem ProofK_noNec.weaken_insert_right (h : ProofK_noNec Γ φ) :
    ProofK_noNec (Γ ∪ₛ ψ) φ :=
  ProofK_noNec.weakening (by intro a ha; simp; exact Or.inr ha) h

/-
----------------------------------------------------------------------------
§ 2. The Deduction Theorem (Forward Direction)
----------------------------------------------------------------------------

**The Deduction Theorem for ProofK_noNec** (forward direction):

If `Γ ∪ {φ} ⊢_noNec ψ`, then `Γ ⊢_noNec (φ ⊃ ψ)`.

This is the standard deduction theorem of propositional logic. It holds for
`ProofK_noNec` because the problematic necessitation rule has been removed.

**Proof**: By induction on the derivation of ψ from Γ ∪ {φ}.
- **Hypothesis**: If ψ ∈ Γ ∪ {φ}, either ψ = φ (use identity) or ψ ∈ Γ (use PL1).
- **Axiom cases**: Axioms are provable in any context; use PL1 to prepend φ.
- **Modus ponens**: From IH on both premises, use PL2 to combine.

This is the only case where the lack of necessitation matters: the `nec` case
would require deriving `Γ ⊢ φ → □χ` from `Γ ⊢ φ → χ`, which is not possible
in general.
-/
theorem deduction_noNec :
    ProofK_noNec (Γ ∪ₛ φ) ψ → ProofK_noNec Γ (φ ⊃ ψ) := by
  intro h;
  -- Let's prove the deduction theorem for `ProofK_noNec` by induction on the derivation.
  have h_induction : ∀ {Δ : Ctx} {ψ : Form}, ProofK_noNec (Γ ∪ {φ}) ψ → ProofK_noNec Γ (φ ⟹ ψ) := by
    intros Δ ψ hψ; induction hψ with
    | hyp hmem =>
    by_cases h : ‹Form› = φ <;> simp_all +decide;
    · exact ProofK_noNec.identity;
    · exact ProofK_noNec.mp ( ProofK_noNec.pl1 ) ( ProofK_noNec.hyp hmem )
    | pl1 =>
    exact ProofK_noNec.mp ( ProofK_noNec.pl1 ) ( ProofK_noNec.pl1 )
    | pl2 =>
    apply ProofK_noNec.mp (ProofK_noNec.pl1) (ProofK_noNec.pl2)
    | pl3 =>
    apply ProofK_noNec.mp (ProofK_noNec.pl1) (ProofK_noNec.pl3)
    | pl4 =>
    exact ProofK_noNec.mp ( ProofK_noNec.pl1 ) ( ProofK_noNec.pl4 )
    | pl5 =>
    exact ProofK_noNec.mp ( ProofK_noNec.pl1 ) ( ProofK_noNec.pl5 )
    | pl6 =>
    apply ProofK_noNec.mp (ProofK_noNec.pl1) (ProofK_noNec.pl6)
    | kdist =>
    exact ProofK_noNec.mp ( ProofK_noNec.pl1 ) ( ProofK_noNec.kdist )
    | mp hpq hp ih1 ih2 =>
    apply ProofK_noNec.mp (ProofK_noNec.mp (ProofK_noNec.pl2) ih1) ih2;
  convert h_induction h using 1;
  exact Γ

/-
----------------------------------------------------------------------------
§ 3. The Deduction Theorem (Converse Direction)
----------------------------------------------------------------------------

**Converse of the Deduction Theorem for ProofK_noNec**:

If `Γ ⊢_noNec (φ ⊃ ψ)`, then `Γ ∪ {φ} ⊢_noNec ψ`.

This direction holds unconditionally, even with necessitation.
-/
theorem conv_deduction_noNec :
    ProofK_noNec Γ (φ ⊃ ψ) → ProofK_noNec (Γ ∪ₛ φ) ψ := by
  intro h;
  apply ProofK_noNec.mp;
  apply ProofK_noNec.weaken_insert_right h;
  exact ProofK_noNec.hyp ( by simp +decide )

/--
**The Deduction Theorem (biconditional)** for ProofK_noNec:

`Γ ∪ {φ} ⊢_noNec ψ  ↔  Γ ⊢_noNec (φ ⊃ ψ)`

This is the full deduction theorem for the necessitation-free fragment of K.
-/
theorem deduction_iff_noNec :
    ProofK_noNec (Γ ∪ₛ φ) ψ ↔ ProofK_noNec Γ (φ ⊃ ψ) :=
  ⟨deduction_noNec, conv_deduction_noNec⟩

end Modal

namespace BasicModal

open Modal

------------------------------------------------------------------------------
-- § 4. Counterexample: The Unrestricted Deduction Theorem Fails
------------------------------------------------------------------------------

/--
**The hypothesis `var 0` is provable under itself**: `{var 0} ⊢K □(var 0)`.

This uses the unrestricted necessitation rule on a hypothesis.
-/
theorem nec_of_hyp : ProofK {Form.var 0} (Form.box (Form.var 0)) :=
  ProofK.nec (ProofK.hyp (Set.mem_singleton _))

/-
**`var 0 → □(var 0)` is NOT valid**: there exists a frame and valuation where it fails.

Countermodel: a two-element frame `{0, 1}` where `0 R 1`, with `var 0` true at `0`
but false at `1`. Then at world `0`: `var 0` is true but `□(var 0)` is false
(because the accessible world `1` falsifies `var 0`).
-/
theorem p_imp_box_p_not_valid :
    ¬ Modal.globalSemCsq.{0} ∅ (Form.var 0 ⊃ Form.box (Form.var 0)) := by
  -- By definition, `globalSemCsq ∅ (p[0] ⟹ □ p[0])` means that for all frames `F` and all valuations `v`, `p[0] ⟹ □ p[0]` is true at `F` and `v`.
  unfold Modal.globalSemCsq;
  push_neg;
  use ⟨ Bool, fun x y => x = false ∧ y = true ⟩;
  use fun n x => if n = 0 ∧ x = false then true else false;
  simp +decide [ Modal.forces ]

/-
**The unrestricted deduction theorem is FALSE for ProofK**.

If the deduction theorem held, then from `{var 0} ⊢K □(var 0)` (which is derivable
via unrestricted necessitation) we would get `∅ ⊢K (var 0 → □(var 0))`. By soundness,
this would make `var 0 → □(var 0)` valid in all frames. But this formula is NOT valid
(it fails in the two-world countermodel above).

This demonstrates that the necessitation rule `nec` is the precise obstacle to the
deduction theorem in modal logic K.
-/
theorem deduction_theorem_fails :
    ¬ (∀ (Γ : Ctx) (φ ψ : Form), ProofK (Γ ∪ₛ φ) ψ → ProofK Γ (φ ⊃ ψ)) := by
  push_neg;
  use ∅, .var 0, .box (.var 0);
  constructor;
  · exact ProofK.nec ( ProofK.hyp ( by simp +decide ) );
  · exact fun h => p_imp_box_p_not_valid <| Modal.soundness _ _ h

end BasicModal