/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Cross-System Product Lemmas for S4.3 Craig Interpolation

This file provides helper lemmas for proving Craig interpolation for S4.3
using a cross-system product model construction: the product of the S43
canonical frame (R-T-WC) with the S5 canonical frame (R-S-T = equivalence).

Key insight: The product of an R-T-WC frame with an R-S-T frame is R-T-WC,
because symmetry of the right component ensures weak connectedness choices
always align.
-/

import ModalLogic.Metatheory.InterpolationS5

open Classical
open Modal
open BasicModal
open BasicModal.ProofK

noncomputable section

/-!
## § 1. Product Frame Preserves Weak Connectedness (R-T-WC × R-S-T → R-T-WC)
-/

/--
The product frame of an R-T-WC frame with an R-S-T (equivalence) frame
is weakly connected.

Proof: Given (w₁,w₂) R (a₁,a₂) and (w₁,w₂) R (b₁,b₂):
- From WC of F₁: a₁ R₁ b₁ ∨ b₁ R₁ a₁
- From symmetry of F₂: a₂ R₂ w₂ and w₂ R₂ b₂, so a₂ R₂ b₂ (trans).
  Similarly b₂ R₂ a₂.
- In either WC case, the second component aligns, giving the product WC.
-/
theorem productFrame_weakly_connected_mixed {F₁ F₂ : Frame.{0}}
    {Z : F₁.states → F₂.states → Prop}
    (hwc₁ : ∀ w₁ w₂ w₃, F₁.rel w₁ w₂ → F₁.rel w₁ w₃ →
      F₁.rel w₂ w₃ ∨ F₁.rel w₃ w₂)
    (hsymm₂ : ∀ w₁ w₂, F₂.rel w₁ w₂ → F₂.rel w₂ w₁)
    (htrans₂ : ∀ w₁ w₂ w₃, F₂.rel w₁ w₂ → F₂.rel w₂ w₃ → F₂.rel w₁ w₃) :
    ∀ w a b : (productFrame F₁ F₂ Z).states,
      (productFrame F₁ F₂ Z).rel w a →
      (productFrame F₁ F₂ Z).rel w b →
      (productFrame F₁ F₂ Z).rel a b ∨ (productFrame F₁ F₂ Z).rel b a := by
  rintro ⟨⟨w₁, w₂⟩, hwZ⟩ ⟨⟨a₁, a₂⟩, haZ⟩ ⟨⟨b₁, b₂⟩, hbZ⟩
  intro ⟨hwa₁, hwa₂⟩ ⟨hwb₁, hwb₂⟩
  -- From symmetry + transitivity of F₂: a₂ R₂ b₂ and b₂ R₂ a₂
  have hab₂ : F₂.rel a₂ b₂ := htrans₂ _ _ _ (hsymm₂ _ _ hwa₂) hwb₂
  have hba₂ : F₂.rel b₂ a₂ := htrans₂ _ _ _ (hsymm₂ _ _ hwb₂) hwa₂
  -- From WC of F₁
  rcases hwc₁ _ _ _ hwa₁ hwb₁ with hab₁ | hba₁
  · exact Or.inl ⟨hab₁, hab₂⟩
  · exact Or.inr ⟨hba₁, hba₂⟩

/-!
## § 2. Cross-System V-Agreement
-/

/--
**Cross-system V-agreement**: Two worlds from different canonical models
(one for AX₁, one for AX₂) agree on all formulas with variables in V.
-/
def crossVAgree (AX₁ AX₂ : Ctx) (V : Finset ℕ)
    (w₁ : World AX₁) (w₂ : World AX₂) : Prop :=
  ∀ χ : Form, vars χ ⊆ V → (World.mem χ w₁ ↔ World.mem χ w₂)

/-!
## § 3. Cross-System Zig/Zag
-/

/--
**Cross-system zig consistency**: The set {χ | □χ ∈ w₂} ∪ {χ | vars χ ⊆ V ∧ χ ∈ w₁'}
is AX₂-consistent, given cross-V-agreement between w₁ (AX₁) and w₂ (AX₂),
and AX₁-canonical accessibility from w₁ to w₁'.
-/
lemma cross_zig_consistent (AX₁ AX₂ : Ctx) (V : Finset ℕ)
    (w₁ : World AX₁) (w₂ : World AX₂)
    (hZ : crossVAgree AX₁ AX₂ V w₁ w₂)
    (w₁' : World AX₁)
    (hR : (canonicalFrame AX₁).rel w₁ w₁') :
    ax_consist AX₂
      ({χ | World.mem (Form.box χ) w₂} ∪
       {χ | vars χ ⊆ V ∧ World.mem χ w₁'}) := by
  intros L hL
  by_contra h_inconsistent
  obtain ⟨L_keep, L_peel, hL_keep, hL_peel, hL_proof⟩ :=
    iterated_five_helper {χ | World.mem (Form.box χ) w₂}
      {χ | vars χ ⊆ V ∧ World.mem χ w₁'} L ⊥ₘ hL
      (Classical.not_not.1 h_inconsistent)
  -- From L_keep: □χ ∈ w₂ for each χ ∈ L_keep
  -- By fin_conj_boxn + box_mono: □(¬(fin_conj L_peel)) ∈ w₂
  have h_box : World.mem (Form.box (∼(fin_conj L_peel))) w₂ := by
    have hboxn : ProofK AX₂ (fin_conj (List.map Form.box L_keep) ⊃
        Form.box (fin_conj L_keep)) := fin_conj_boxn
    have hfin_box : World.mem (fin_conj (List.map Form.box L_keep)) w₂ := by
      apply fin_conj_mem_maximal; intro χ hχ
      rw [List.mem_map] at hχ; obtain ⟨φ, hφ_in, rfl⟩ := hχ
      exact hL_keep φ hφ_in
    have hbox_conj : World.mem (Form.box (fin_conj L_keep)) w₂ :=
      World.derives w₂ hfin_box hboxn
    exact World.derives w₂ hbox_conj (box_mono hL_proof)
  -- vars(□(¬(fin_conj L_peel))) ⊆ V
  have h_vars : vars (Form.box (∼(fin_conj L_peel))) ⊆ V := by
    simp +decide [vars]
    exact vars_fin_conj_of_all L_peel V fun ψ hψ => (hL_peel ψ hψ).1
  -- By cross-V-agreement: □(¬(fin_conj L_peel)) ∈ w₁
  have h_box_w1 : World.mem (Form.box (∼(fin_conj L_peel))) w₁ :=
    (hZ _ h_vars).2 h_box
  -- From w₁ R w₁': ¬(fin_conj L_peel) ∈ w₁'
  have h_neg : World.mem (∼(fin_conj L_peel)) w₁' := hR _ h_box_w1
  -- But fin_conj L_peel ∈ w₁' (from individual elements)
  have h_pos : World.mem (fin_conj L_peel) w₁' :=
    fin_conj_mem_maximal w₁' L_peel fun ψ hψ => (hL_peel ψ hψ).2
  exact World.no_contradiction w₁' _ ⟨h_pos, h_neg⟩

/--
**Cross-system zig**: If w₁ (AX₁) and w₂ (AX₂) cross-V-agree, and w₁ R₁ w₁',
then ∃ w₂' with w₂ R₂ w₂' and w₁' cross-V-agrees with w₂'.
-/
theorem cross_V_zig (AX₁ AX₂ : Ctx) (V : Finset ℕ)
    (w₁ : World AX₁) (w₂ : World AX₂)
    (hZ : crossVAgree AX₁ AX₂ V w₁ w₂)
    (w₁' : World AX₁)
    (hR : (canonicalFrame AX₁).rel w₁ w₁') :
    ∃ w₂' : World AX₂,
      (canonicalFrame AX₂).rel w₂ w₂' ∧ crossVAgree AX₁ AX₂ V w₁' w₂' := by
  have h_consistent := cross_zig_consistent AX₁ AX₂ V w₁ w₂ hZ w₁' hR
  obtain ⟨w₂', hw₂'⟩ := lindenbaum AX₂ _ h_consistent
  refine ⟨⟨w₂', hw₂'.1⟩, ?_, ?_⟩
  · exact fun φ hφ => hw₂'.2 (Or.inl hφ)
  · intro χ hχ
    by_cases h : World.mem χ w₁'
    · constructor
      · intro _; exact hw₂'.2 (Or.inr ⟨hχ, h⟩)
      · intro _; exact h
    · constructor
      · intro habs; exact absurd habs h
      · intro h_w2'
        have h_neg : World.mem (∼χ) w₁' := (World.not_mem_iff w₁' χ).mp h
        have h_neg_vars : vars (∼χ) ⊆ V := by simp +decide [vars]; exact hχ
        have h_neg_w2' : World.mem (∼χ) ⟨w₂', hw₂'.1⟩ :=
          hw₂'.2 (Or.inr ⟨h_neg_vars, h_neg⟩)
        exact absurd h_w2' ((World.not_mem_iff ⟨w₂', hw₂'.1⟩ χ).mpr h_neg_w2')

/--
**Cross-system zag consistency**: The set {χ | □χ ∈ w₁} ∪ {χ | vars χ ⊆ V ∧ χ ∈ w₂'}
is AX₁-consistent, given cross-V-agreement between w₁ (AX₁) and w₂ (AX₂),
and AX₂-canonical accessibility from w₂ to w₂'.
-/
lemma cross_zag_consistent (AX₁ AX₂ : Ctx) (V : Finset ℕ)
    (w₁ : World AX₁) (w₂ : World AX₂)
    (hZ : crossVAgree AX₁ AX₂ V w₁ w₂)
    (w₂' : World AX₂)
    (hR : (canonicalFrame AX₂).rel w₂ w₂') :
    ax_consist AX₁
      ({χ | World.mem (Form.box χ) w₁} ∪
       {χ | vars χ ⊆ V ∧ World.mem χ w₂'}) := by
  intros L hL
  by_contra h_inconsistent
  obtain ⟨L_keep, L_peel, hL_keep, hL_peel, hL_proof⟩ :=
    iterated_five_helper {χ | World.mem (Form.box χ) w₁}
      {χ | vars χ ⊆ V ∧ World.mem χ w₂'} L ⊥ₘ hL
      (Classical.not_not.1 h_inconsistent)
  have h_box : World.mem (Form.box (∼(fin_conj L_peel))) w₁ := by
    have hboxn : ProofK AX₁ (fin_conj (List.map Form.box L_keep) ⊃
        Form.box (fin_conj L_keep)) := fin_conj_boxn
    have hfin_box : World.mem (fin_conj (List.map Form.box L_keep)) w₁ := by
      apply fin_conj_mem_maximal; intro χ hχ
      rw [List.mem_map] at hχ; obtain ⟨φ, hφ_in, rfl⟩ := hχ
      exact hL_keep φ hφ_in
    have hbox_conj : World.mem (Form.box (fin_conj L_keep)) w₁ :=
      World.derives w₁ hfin_box hboxn
    exact World.derives w₁ hbox_conj (box_mono hL_proof)
  have h_vars : vars (Form.box (∼(fin_conj L_peel))) ⊆ V := by
    simp +decide [vars]
    exact vars_fin_conj_of_all L_peel V fun ψ hψ => (hL_peel ψ hψ).1
  -- By cross-V-agreement: □(¬(fin_conj L_peel)) ∈ w₂
  have h_box_w2 : World.mem (Form.box (∼(fin_conj L_peel))) w₂ :=
    (hZ _ h_vars).1 h_box
  -- From w₂ R w₂': ¬(fin_conj L_peel) ∈ w₂'
  have h_neg : World.mem (∼(fin_conj L_peel)) w₂' := hR _ h_box_w2
  have h_pos : World.mem (fin_conj L_peel) w₂' :=
    fin_conj_mem_maximal w₂' L_peel fun ψ hψ => (hL_peel ψ hψ).2
  exact World.no_contradiction w₂' _ ⟨h_pos, h_neg⟩

/--
**Cross-system zag**: If w₁ (AX₁) and w₂ (AX₂) cross-V-agree, and w₂ R₂ w₂',
then ∃ w₁' with w₁ R₁ w₁' and w₁' cross-V-agrees with w₂'.
-/
theorem cross_V_zag (AX₁ AX₂ : Ctx) (V : Finset ℕ)
    (w₁ : World AX₁) (w₂ : World AX₂)
    (hZ : crossVAgree AX₁ AX₂ V w₁ w₂)
    (w₂' : World AX₂)
    (hR : (canonicalFrame AX₂).rel w₂ w₂') :
    ∃ w₁' : World AX₁,
      (canonicalFrame AX₁).rel w₁ w₁' ∧ crossVAgree AX₁ AX₂ V w₁' w₂' := by
  have h_consistent := cross_zag_consistent AX₁ AX₂ V w₁ w₂ hZ w₂' hR
  obtain ⟨w₁', hw₁'⟩ := lindenbaum AX₁ _ h_consistent
  refine ⟨⟨w₁', hw₁'.1⟩, ?_, ?_⟩
  · exact fun φ hφ => hw₁'.2 (Or.inl hφ)
  · intro χ hχ
    by_cases h : World.mem χ w₂'
    · constructor
      · intro _; exact h
      · intro _; exact hw₁'.2 (Or.inr ⟨hχ, h⟩)
    · constructor
      · intro h_w1'
        have h_neg : World.mem (∼χ) w₂' := (World.not_mem_iff w₂' χ).mp h
        have h_neg_vars : vars (∼χ) ⊆ V := by simp +decide [vars]; exact hχ
        have h_neg_w1' : World.mem (∼χ) ⟨w₁', hw₁'.1⟩ :=
          hw₁'.2 (Or.inr ⟨h_neg_vars, h_neg⟩)
        exact absurd h_w1' ((World.not_mem_iff ⟨w₁', hw₁'.1⟩ χ).mpr h_neg_w1')
      · intro habs; exact absurd habs h

end
