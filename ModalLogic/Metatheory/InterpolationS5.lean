/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen

# Craig Interpolation for Modal Logic S5

This file proves the **Craig Interpolation Property (CIP)** for modal logic S5:

> If `S5Axioms ⊢K (φ ⊃ ψ)`, then there exists a formula `θ` (the *interpolant*)
> such that:
> 1. `S5Axioms ⊢K (φ ⊃ θ)`
> 2. `S5Axioms ⊢K (θ ⊃ ψ)`
> 3. `vars θ ⊆ vars φ ∩ vars ψ`

## Proof Strategy

The proof adapts the K interpolation proof (from `Interpolation.lean`) to S5.
The main components are:

1. **V-bisimulation on the S5 canonical model**: The canonical frame for S5 is an
   equivalence relation. The V-agreement relation (two maximal consistent sets
   agreeing on all formulas with variables in V) forms a V-bisimulation.

2. **Product model preserves equivalence**: The product frame of two equivalence
   frames (with a V-bisimulation as the linking relation) is again an equivalence
   frame. This is needed to apply S5 soundness to the product model.

3. **The interpolation argument**: Identical to K, but using S5 axioms,
   completeness_S5, and the equivalence-preserving product model.

## References

- Blackburn, de Rijke, Venema. *Modal Logic*. Cambridge University Press, 2001.
-/

import ModalLogic.Metatheory.Interpolation

open Classical
open Modal
open BasicModal
open BasicModal.ProofK

noncomputable section

/-!
## § 1. V-Agreement for Arbitrary Axiom Sets
-/

/--
**V-agreement on the canonical model** for an arbitrary axiom set AX:
Two maximal AX-consistent worlds agree on all formulas whose variables lie in V.
-/
def canonicalVAgreeAX (AX : Ctx) (V : Finset ℕ) (w₁ w₂ : World AX) : Prop :=
  ∀ χ : Form, vars χ ⊆ V → (World.mem χ w₁ ↔ World.mem χ w₂)

/-!
## § 2. Zig/Zag for the Canonical Model (Generalized)
-/

/-
**Zig consistency (generalized)**: The set `{χ | □χ ∈ w₂} ∪ {χ | vars χ ⊆ V ∧ χ ∈ w₁'}`
is AX-consistent, given V-agreement between w₁, w₂ and canonical accessibility
from w₁ to w₁'.
-/
lemma canonical_zig_consistent_AX (AX : Ctx) (V : Finset ℕ)
    (w₁ w₂ : World AX)
    (hZ : canonicalVAgreeAX AX V w₁ w₂)
    (w₁' : World AX)
    (hR : (canonicalFrame AX).rel w₁ w₁') :
    ax_consist AX
      ({χ | World.mem (Form.box χ) w₂} ∪
       {χ | vars χ ⊆ V ∧ World.mem χ w₁'}) := by
  intros L hL
  by_contra h_inconsistent;
  obtain ⟨L_keep, L_peel, hL_keep, hL_peel, hL⟩ : ∃ L_keep L_peel : List Form, (∀ ψ ∈ L_keep, ψ ∈ {χ | World.mem (Form.box χ) w₂}) ∧ (∀ ψ ∈ L_peel, ψ ∈ {χ | vars χ ⊆ V ∧ World.mem χ w₁'}) ∧ ProofK AX (fin_conj L_keep ⊃ (fin_conj L_peel ⊃ ⊥ₘ)) := by
    apply iterated_five_helper;
    exact hL;
    exact Classical.not_not.1 h_inconsistent;
  -- From L_keep: all □χ ∈ w₂ for χ ∈ L_keep, so □(fin_conj L_keep) ∈ w₂ (via fin_conj_boxn). By box_mono: □(∼(fin_conj L_peel)) ∈ w₂.
  have h_box : World.mem (Form.box (∼(fin_conj L_peel))) w₂ := by
    have hboxn : ProofK AX (fin_conj (List.map (fun x => Form.box x) L_keep) ⊃ Form.box (fin_conj L_keep)) :=
      fin_conj_boxn
    have hfin_box : World.mem (fin_conj (List.map (fun x => Form.box x) L_keep)) w₂ := by
      apply fin_conj_mem_maximal; (
      aesop)
    have hbox_conj : World.mem (Form.box (fin_conj L_keep)) w₂ :=
      World.derives w₂ hfin_box hboxn
    apply World.derives w₂ hbox_conj
    exact box_mono hL
  -- Since vars(∼(fin_conj L_peel)) ⊆ V (all elements of L_peel have vars ⊆ V), by V-agreement (hZ): □(∼(fin_conj L_peel)) ∈ w₁.
  have h_box_w1 : World.mem (Form.box (∼(fin_conj L_peel))) w₁ := by
    have h_vars : vars (Form.box (∼(fin_conj L_peel))) ⊆ V := by
      simp +decide [ vars ];
      exact vars_fin_conj_of_all L_peel V fun ψ hψ => hL_peel ψ hψ |>.1;
    exact hZ _ h_vars |>.2 h_box;
  have h_contradiction : World.mem (¬ₘ(fin_conj L_peel)) w₁' ∧ World.mem (fin_conj L_peel) w₁' := by
    exact ⟨ hR _ h_box_w1, fin_conj_mem_maximal _ _ fun ψ hψ => hL_peel _ hψ |>.2 ⟩;
  exact World.no_contradiction w₁' _ ⟨ h_contradiction.2, h_contradiction.1 ⟩

/-
**Zig property (generalized)**: If w₁ and w₂ are V-agreeing worlds in the
canonical model for AX, and w₁ sees w₁', then there exists w₂' seen by w₂
that V-agrees with w₁'.
-/
theorem canonical_V_zig_AX (AX : Ctx) (V : Finset ℕ)
    (w₁ w₂ : World AX)
    (hZ : canonicalVAgreeAX AX V w₁ w₂)
    (w₁' : World AX)
    (hR : (canonicalFrame AX).rel w₁ w₁') :
    ∃ w₂' : World AX,
      (canonicalFrame AX).rel w₂ w₂' ∧ canonicalVAgreeAX AX V w₁' w₂' := by
  have h_consistent := canonical_zig_consistent_AX AX V w₁ w₂ hZ w₁' hR;
  obtain ⟨w₂', hw₂'⟩ := lindenbaum AX _ h_consistent;
  refine' ⟨ ⟨ w₂', hw₂'.1 ⟩, _, _ ⟩;
  · exact fun φ hφ => hw₂'.2 ( Or.inl hφ );
  · intro χ hχ; by_cases h : World.mem χ w₁' <;> simp_all ;
    · exact hw₂'.2 ( Or.inr ⟨ hχ, h ⟩ );
    · have h_neg : World.mem (∼χ) w₁' :=
        (World.not_mem_iff w₁' χ).mp h;
      have h_neg_vars : vars (∼χ) ⊆ V := by
        -- Since the variables of the negation of χ are the same as the variables of χ, and χ's variables are a subset of V, the negation's variables must also be a subset of V.
        have h_vars_neg : vars (¬ₘχ) = vars χ := by
          exact vars_neg χ
        exact h_vars_neg.symm ▸ hχ;
      have h_neg_mem : World.mem (∼χ) ⟨w₂', hw₂'.1⟩ :=
        hw₂'.2 ( Or.inr ⟨ h_neg_vars, h_neg ⟩ );
      exact (World.not_mem_iff ⟨w₂', hw₂'.left⟩ χ).mpr h_neg_mem

/-
**Zag property (generalized)**: Symmetric version of the zig property.
-/
theorem canonical_V_zag_AX (AX : Ctx) (V : Finset ℕ)
    (w₁ w₂ : World AX)
    (hZ : canonicalVAgreeAX AX V w₁ w₂)
    (w₂' : World AX)
    (hR : (canonicalFrame AX).rel w₂ w₂') :
    ∃ w₁' : World AX,
      (canonicalFrame AX).rel w₁ w₁' ∧ canonicalVAgreeAX AX V w₁' w₂' := by
  convert canonical_V_zig_AX AX V w₂ w₁ ( fun χ hχ => ?_ ) w₂' hR using 1;
  ·
    funext w₁'; simp [canonicalVAgreeAX];
    exact fun _ => ⟨ fun h χ hχ => ( h χ hχ ).symm, fun h χ hχ => ( h χ hχ ).symm ⟩;
  · exact hZ χ hχ |> Iff.symm

/-!
## § 3. Product Frame Preserves Equivalence
-/

/-
The product frame of two reflexive frames (with a V-bisimulation Z) is reflexive.
-/
theorem productFrame_reflexive {F₁ F₂ : Frame.{0}}
    {Z : F₁.states → F₂.states → Prop}
    (hrefl₁ : ∀ w, F₁.rel w w)
    (hrefl₂ : ∀ w, F₂.rel w w) :
    ∀ w : (productFrame F₁ F₂ Z).states, (productFrame F₁ F₂ Z).rel w w := by
  exact fun w => ⟨ hrefl₁ _, hrefl₂ _ ⟩

/-
The product frame of two symmetric frames is symmetric.
-/
theorem productFrame_symmetric {F₁ F₂ : Frame.{0}}
    {Z : F₁.states → F₂.states → Prop}
    (hsymm₁ : ∀ w₁ w₂, F₁.rel w₁ w₂ → F₁.rel w₂ w₁)
    (hsymm₂ : ∀ w₁ w₂, F₂.rel w₁ w₂ → F₂.rel w₂ w₁) :
    ∀ w₁ w₂ : (productFrame F₁ F₂ Z).states,
      (productFrame F₁ F₂ Z).rel w₁ w₂ → (productFrame F₁ F₂ Z).rel w₂ w₁ := by
  exact fun w₁ w₂ h => ⟨ hsymm₁ _ _ h.1, hsymm₂ _ _ h.2 ⟩

/-
The product frame of two transitive frames is transitive.
-/
theorem productFrame_transitive {F₁ F₂ : Frame.{0}}
    {Z : F₁.states → F₂.states → Prop}
    (htrans₁ : ∀ w₁ w₂ w₃, F₁.rel w₁ w₂ → F₁.rel w₂ w₃ → F₁.rel w₁ w₃)
    (htrans₂ : ∀ w₁ w₂ w₃, F₂.rel w₁ w₂ → F₂.rel w₂ w₃ → F₂.rel w₁ w₃) :
    ∀ w₁ w₂ w₃ : (productFrame F₁ F₂ Z).states,
      (productFrame F₁ F₂ Z).rel w₁ w₂ → (productFrame F₁ F₂ Z).rel w₂ w₃ →
      (productFrame F₁ F₂ Z).rel w₁ w₃ := by
  exact fun w₁ w₂ w₃ h₁ h₂ => ⟨ htrans₁ _ _ _ h₁.1 h₂.1, htrans₂ _ _ _ h₁.2 h₂.2 ⟩

/-!
## § 4. S5 Axiom Validity in the Product Frame
-/

/-
S5 axioms are valid in any equivalence frame (i.e., reflexive + symmetric + transitive).
This is a helper that bundles the S5 axiom validity check for use with `soundness`.
-/
theorem S5Axioms_valid_in_equiv_frame (F : Frame.{0})
    (v : ℕ → F.states → Prop)
    (hrefl : ∀ w, F.rel w w)
    (hsymm : ∀ w₁ w₂, F.rel w₁ w₂ → F.rel w₂ w₁)
    (htrans : ∀ w₁ w₂ w₃, F.rel w₁ w₂ → F.rel w₂ w₃ → F.rel w₁ w₃) :
    ∀ ax, ∀ x, ax ∈ S5Axioms → forces F v x ax := by
  intro ax x hx;
  rcases hx with ( ⟨ ψ, rfl ⟩ | ⟨ ψ, rfl ⟩ );
  · exact fun h => h x ( hrefl x );
  · simp +decide [ forces ];
    exact fun y hy₁ hy₂ u hu => ⟨ y, htrans _ _ _ ( hsymm _ _ hu ) hy₁, hy₂ ⟩

/-!
## § 5. Syntactic Craig Interpolation for S5
-/

/-
**Syntactic Craig Interpolation for S5**: If `S5Axioms ⊢K (φ ⊃ ψ)`, then there
exists an interpolant θ with `vars θ ⊆ vars φ ∩ vars ψ`, `S5Axioms ⊢K (φ ⊃ θ)`,
and `S5Axioms ⊢K (θ ⊃ ψ)`.
-/
theorem syntactic_craig_interpolation_S5 (φ ψ : Form)
    (h : S5Axioms ⊢K (φ ⊃ ψ)) :
    ∃ θ : Form, (S5Axioms ⊢K (φ ⊃ θ)) ∧ (S5Axioms ⊢K (θ ⊃ ψ)) ∧
      vars θ ⊆ vars φ ∩ vars ψ := by
  convert Classical.byContradiction _
  intro h_contra
  set V := vars φ ∩ vars ψ
  set SigmaSet := {χ : Form | vars χ ⊆ V ∧ ProofK S5Axioms (φ ⊃ χ)} ∪ {∼ψ}
  by_cases h_consistent : ax_consist S5Axioms SigmaSet
  · -- Case 1: SigmaSet is consistent → build countermodel
    obtain ⟨w₂, hw₂⟩ : ∃ w₂ : World S5Axioms,
        ∼ψ ∈ w₂.val ∧ ∀ χ : Form, vars χ ⊆ V → ProofK S5Axioms (φ ⊃ χ) → χ ∈ w₂.val := by
      have := lindenbaum S5Axioms SigmaSet h_consistent
      obtain ⟨Γ', hΓ₁, hΓ₂⟩ := this; use ⟨Γ', hΓ₁⟩; aesop
    -- Build w₁ with φ and V-agreement with w₂
    have h_delta_consistent : ax_consist S5Axioms
        ({φ} ∪ {χ : Form | vars χ ⊆ V ∧ χ ∈ w₂.val}) := by
      intro L hL hL'
      obtain ⟨L', hL'_subset, hL'_proof⟩ : ∃ L' : List Form,
          (∀ ψ ∈ L', ψ ∈ {χ : Form | vars χ ⊆ V ∧ χ ∈ w₂.val}) ∧
          ProofK S5Axioms (fin_conj L' ⊃ (φ ⊃ ⊥ₘ)) := by
        exact five_helper S5Axioms {χ | vars χ ⊆ V ∧ χ ∈ w₂.val} φ L ⊥ₘ
          (fun ψ hψ => by
            have := hL ψ hψ
            simp at this
            rcases this with rfl | ⟨h1, h2⟩
            · right; rfl
            · left; exact ⟨h1, h2⟩) hL'
      have h_neg_fin_conj_L'_in_w2 : ∼(fin_conj L') ∈ w₂.val := by
        apply hw₂.right
        · have h_vars_fin_conj : vars (fin_conj L') ⊆ V := by
            apply vars_fin_conj_of_all
            exact fun ψ hψ => hL'_subset ψ hψ |>.1
          convert h_vars_fin_conj using 1
          exact vars_neg (fin_conj L')
        · exact conj_imp_neg_rearrange hL'_proof
      have h_fin_conj_L'_in_w2 : fin_conj L' ∈ w₂.val := by
        exact fin_conj_mem_maximal w₂ L' fun ψ hψ => hL'_subset ψ hψ |>.2
      exact w₂.no_contradiction _ ⟨h_fin_conj_L'_in_w2, h_neg_fin_conj_L'_in_w2⟩
    obtain ⟨w₁, hw₁⟩ : ∃ w₁ : World S5Axioms,
        φ ∈ w₁.val ∧ ∀ χ : Form, vars χ ⊆ V → (χ ∈ w₁.val ↔ χ ∈ w₂.val) := by
      obtain ⟨w₁, hw₁⟩ : ∃ w₁ : World S5Axioms,
          {φ} ∪ {χ : Form | vars χ ⊆ V ∧ χ ∈ w₂.val} ⊆ w₁.val := by
        have := lindenbaum S5Axioms _ h_delta_consistent
        exact ⟨⟨this.choose, this.choose_spec.1⟩, this.choose_spec.2⟩
      refine' ⟨w₁, _, _⟩ <;> simp_all [Set.subset_def]
      intro χ hχ
      constructor
      · -- Forward: χ ∈ w₁ → χ ∈ w₂ by contradiction using maximality
        intro hχw₁
        by_contra hχw₂
        have hχneg : World.mem (∼χ) w₂ := (World.not_mem_iff w₂ χ).mp hχw₂
        have hχneg_vars : vars (∼χ) ⊆ V := by rw [vars_neg]; exact hχ
        have hχneg_w₁ : World.mem (∼χ) w₁ := hw₁.2 (∼χ) hχneg_vars hχneg
        exact World.no_contradiction w₁ χ ⟨hχw₁, hχneg_w₁⟩
      · exact hw₁.2 χ hχ
    -- Truth lemma
    have h_forces_w1 : forces (canonicalFrame S5Axioms) canonicalVal w₁ φ := by
      exact truthLemma S5Axioms w₁ φ |>.2 hw₁.1
    have h_forces_w2 : ¬forces (canonicalFrame S5Axioms) canonicalVal w₂ ψ := by
      rw [truthLemma]
      exact fun h => World.no_contradiction w₂ ψ ⟨h, hw₂.1⟩
    -- V-bisimulation
    set Z := fun (w₁ w₂ : World S5Axioms) => ∀ χ : Form, vars χ ⊆ V → (χ ∈ w₁.val ↔ χ ∈ w₂.val)
    have h_bisimulation : VBisimulation (canonicalFrame S5Axioms)
        (canonicalFrame S5Axioms) canonicalVal canonicalVal V Z := by
      constructor
      · intro w₁ w₂ hZ n hn
        specialize hZ (Form.var n); simp_all [canonicalVal]
        exact hZ (by simpa [vars] using hn)
      · intros w₁ w₂ hZ v₁' hv₁'
        apply canonical_V_zig_AX S5Axioms V w₁ w₂ hZ v₁' hv₁'
      · intros w₁ w₂ hZ v₂' hv₂'
        obtain ⟨v₁', hv₁', hv₁'Z⟩ := canonical_V_zag_AX S5Axioms V w₁ w₂ hZ v₂' hv₂'
        use v₁'; exact ⟨hv₁', hv₁'Z⟩
    -- Product model
    have h_product_forces_w1 :
        forces (productFrame (canonicalFrame S5Axioms) (canonicalFrame S5Axioms) Z)
          (productVal (canonicalFrame S5Axioms) (canonicalFrame S5Axioms) Z
            canonicalVal canonicalVal (vars φ))
          ⟨(w₁, w₂), hw₁.2⟩ φ := by
      apply (product_preserves_left_zig h_bisimulation.zig φ
        (by exact Finset.Subset.refl _) w₁ w₂ hw₁.2).mpr h_forces_w1
    have h_product_forces_w2 :
        ¬forces (productFrame (canonicalFrame S5Axioms) (canonicalFrame S5Axioms) Z)
          (productVal (canonicalFrame S5Axioms) (canonicalFrame S5Axioms) Z
            canonicalVal canonicalVal (vars φ))
          ⟨(w₁, w₂), hw₁.2⟩ ψ := by
      rw [product_preserves_right_V]
      exact h_forces_w2
      exact fun w₁ w₂ a n a_1 => h_bisimulation.atoms w₁ w₂ a n a_1
      · exact fun w₁ w₂ h u₂ hu₂ => by
          obtain ⟨u₁, hu₁, hu₁'⟩ := h_bisimulation.zag w₁ w₂ h u₂ hu₂
          exact ⟨u₁, hu₁, hu₁'⟩
      · exact fun n hn₁ hn₂ => Finset.mem_inter.mpr ⟨hn₂, hn₁⟩
    -- Get canonical frame properties for S5
    have hrefl_canon : ∀ (w : World S5Axioms), (canonicalFrame S5Axioms).rel w w := by
      intro w'
      unfold canonicalFrame; simp
      intro ψ' hbox
      have hT_in_axioms : (□ψ' ⊃ ψ') ∈ S5Axioms := by left; exact ⟨ψ', rfl⟩
      have hT_axiom : ProofK S5Axioms (□ψ' ⊃ ψ') := hyp hT_in_axioms
      have hT_imp_in_w' : World.mem (□ψ' ⊃ ψ') w' := by
        apply World.proves w' (L := [])
        · intro χ hmem; cases hmem
        · simp [fin_conj]; exact k_intro hT_axiom
      exact World.mp w' hT_imp_in_w' hbox
    have heucl_canon : ∀ (w₁ w₂ w₃ : World S5Axioms),
        (canonicalFrame S5Axioms).rel w₁ w₂ →
        (canonicalFrame S5Axioms).rel w₁ w₃ →
        (canonicalFrame S5Axioms).rel w₂ w₃ := by
      intro w₁' w₂' w₃' hrel₁₂ hrel₁₃
      unfold canonicalFrame at *; simp at *
      intro ψ' hbox_ψ
      have hdia_box : World.mem (◇(□ψ')) w₁' := by
        by_contra hnot_dia
        have hneg_dia : World.mem (∼(◇(□ψ'))) w₁' :=
          (World.not_mem_iff w₁' (◇(□ψ'))).mp hnot_dia
        have hbox_not_box : World.mem (□(∼(□ψ'))) w₁' :=
          (World.double_neg w₁' (□(∼(□ψ')))).mpr hneg_dia
        have hnot_box : World.mem (∼(□ψ')) w₂' := hrel₁₂ (∼(□ψ')) hbox_not_box
        have : ¬World.mem (□ψ') w₂' := (World.not_mem_iff w₂' (□ψ')).mpr hnot_box
        exact this hbox_ψ
      have hbox_ψ_in_w₁ : World.mem (□ψ') w₁' := by
        have h5_axiom : (◇(∼ψ') ⊃ □◇(∼ψ')) ∈ S5Axioms := by right; exact ⟨∼ψ', rfl⟩
        have h5_prf : ProofK S5Axioms (◇(∼ψ') ⊃ □◇(∼ψ')) := hyp h5_axiom
        have h_dual : ProofK S5Axioms (◇(□ψ') ⊃ □ψ') := mp euclid_dual h5_prf
        have h_dual_in : World.mem (◇(□ψ') ⊃ □ψ') w₁' := by
          apply World.proves w₁' (L := [])
          · intro χ hmem; cases hmem
          · simp [fin_conj]; exact k_intro h_dual
        exact World.mp w₁' h_dual_in hdia_box
      exact hrel₁₃ ψ' hbox_ψ_in_w₁
    have hsymm_canon : ∀ (w₁ w₂ : World S5Axioms),
        (canonicalFrame S5Axioms).rel w₁ w₂ →
        (canonicalFrame S5Axioms).rel w₂ w₁ := by
      intro w₁' w₂' hrel₁₂
      exact heucl_canon w₁' w₂' w₁' hrel₁₂ (hrefl_canon w₁')
    have htrans_canon : ∀ (w₁ w₂ w₃ : World S5Axioms),
        (canonicalFrame S5Axioms).rel w₁ w₂ →
        (canonicalFrame S5Axioms).rel w₂ w₃ →
        (canonicalFrame S5Axioms).rel w₁ w₃ := by
      intro w₁' w₂' w₃' hrel₁₂ hrel₂₃
      have : (canonicalFrame S5Axioms).rel w₂' w₁' := hsymm_canon w₁' w₂' hrel₁₂
      exact heucl_canon w₂' w₁' w₃' this hrel₂₃
    -- Apply soundness to the product frame
    apply h_product_forces_w2
    have hsound := soundness S5Axioms (φ ⊃ ψ) h
    apply hsound
    · intro ax x hax
      apply S5Axioms_valid_in_equiv_frame
      · exact productFrame_reflexive hrefl_canon hrefl_canon
      · exact productFrame_symmetric hsymm_canon hsymm_canon
      · exact productFrame_transitive htrans_canon htrans_canon
      · exact hax
    · exact h_product_forces_w1
  · -- Case 2: SigmaSet is inconsistent → extract interpolant
    obtain ⟨L', hL'⟩ : ∃ L' : List Form,
        (∀ ψ ∈ L', ψ ∈ {χ : Form | vars χ ⊆ V ∧ ProofK S5Axioms (φ ⊃ χ)}) ∧
        ProofK S5Axioms (fin_conj L' ⊃ (∼ψ ⊃ ⊥ₘ)) := by
      exact five S5Axioms {χ | vars χ ⊆ V ∧ S5Axioms ⊢K φ ⟹ χ} (¬ₘψ) h_consistent
    have h_fin_conj_L'_implies_psi : ProofK S5Axioms (fin_conj L' ⊃ ψ) := by
      apply cut hL'.right; apply dne
    refine' h_contra ⟨fin_conj L', _, _, _⟩ <;> simp_all
    · apply phi_implies_fin_conj
      exact fun χ hχ => hL'.1 χ hχ |>.2
    · exact vars_fin_conj_of_all L' V fun χ hχ => hL'.1 χ hχ |>.1

/-!
## § 6. Craig Interpolation for S5
-/

/--
**Craig Interpolation for Modal Logic S5**.

If `S5Axioms ⊢K (φ ⊃ ψ)`, then there exists a formula θ such that:
- `S5Axioms ⊢K (φ ⊃ θ)`
- `S5Axioms ⊢K (θ ⊃ ψ)`
- `vars θ ⊆ vars φ ∩ vars ψ`
-/
theorem craig_interpolation_S5 (φ ψ : Form) (h : S5Axioms ⊢K (φ ⊃ ψ)) :
    ∃ θ : Form, (S5Axioms ⊢K (φ ⊃ θ)) ∧ (S5Axioms ⊢K (θ ⊃ ψ)) ∧
      vars θ ⊆ vars φ ∩ vars ψ :=
  syntactic_craig_interpolation_S5 φ ψ h

/--
**Semantic Craig Interpolation for S5**: If φ → ψ is valid in all equivalence frames,
then there exists an interpolant θ.
-/
theorem semantic_craig_interpolation_S5 (φ ψ : Form)
    (hvalid : ∀ (F : Frame.{0}) (v : ℕ → F.states → Prop),
      (∀ w, F.rel w w) →
      (∀ w₁ w₂, F.rel w₁ w₂ → F.rel w₂ w₁) →
      (∀ w₁ w₂ w₃, F.rel w₁ w₂ → F.rel w₂ w₃ → F.rel w₁ w₃) →
      ∀ w, forces F v w φ → forces F v w ψ) :
    ∃ θ : Form, vars θ ⊆ vars φ ∩ vars ψ ∧
      (∀ (F : Frame.{0}) (v : ℕ → F.states → Prop),
        (∀ w, F.rel w w) →
        (∀ w₁ w₂, F.rel w₁ w₂ → F.rel w₂ w₁) →
        (∀ w₁ w₂ w₃, F.rel w₁ w₂ → F.rel w₂ w₃ → F.rel w₁ w₃) →
        ∀ w, forces F v w φ → forces F v w θ) ∧
      (∀ (F : Frame.{0}) (v : ℕ → F.states → Prop),
        (∀ w, F.rel w w) →
        (∀ w₁ w₂, F.rel w₁ w₂ → F.rel w₂ w₁) →
        (∀ w₁ w₂ w₃, F.rel w₁ w₂ → F.rel w₂ w₃ → F.rel w₁ w₃) →
        ∀ w, forces F v w θ → forces F v w ψ) := by
  -- By completeness_S5, ⊢S5 (φ ⊃ ψ)
  have h_syn : S5Axioms ⊢K (φ ⊃ ψ) := by
    apply completeness_S5; intro F v hrefl hsymm htrans w
    exact hvalid F v hrefl hsymm htrans w
  obtain ⟨θ, h1, h2, hvars⟩ := syntactic_craig_interpolation_S5 φ ψ h_syn
  refine ⟨θ, hvars, ?_, ?_⟩
  · intro F v hrefl hsymm htrans w hφ
    exact (soundness S5Axioms (φ ⊃ θ) h1) F v
      (fun ax x hax => S5Axioms_valid_in_equiv_frame F v hrefl hsymm htrans ax x hax) w hφ
  · intro F v hrefl hsymm htrans w hθ
    exact (soundness S5Axioms (θ ⊃ ψ) h2) F v
      (fun ax x hax => S5Axioms_valid_in_equiv_frame F v hrefl hsymm htrans ax x hax) w hθ

end