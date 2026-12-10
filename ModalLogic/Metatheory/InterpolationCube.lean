/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen

# Craig interpolation and Beth definability for the fifteen cube logics

This file generalises the product-model proof of Craig interpolation for S5
(`InterpolationS5.lean`) to every logic of the modal cube.

The S5 proof uses three facts about S5 and its frames:

1. the canonical frame of S5 is an equivalence frame;
2. S5 is sound for equivalence frames;
3. the product of two equivalence frames, linked by a V-bisimulation, is again
   an equivalence frame.

Section 3 abstracts over these facts. `craig_interpolation_of_frames` proves
interpolation for any axiom set `AX` and frame class `C` such that the canonical
frame of `AX` lies in `C`, `AX` is sound for `C`, and `C` is closed under
products linked by a relation with the zig property.

Section 5 checks the three conditions for the fifteen cube logics. Each logic
is determined by its own axioms among T, B, 4, D and 5, and each axiom by a
frame condition (reflexivity, symmetry, transitivity, seriality, Euclideanness).
The first three and Euclideanness are preserved componentwise by the product.
Seriality needs the zig property: a successor of the first component has a
Z-linked successor of the second component.

The same three conditions give a uniform completeness theorem
(`completeness_of_canonical`), and with closure of the axiom set under renaming
variables they give Beth definability (`beth_of_frames`).

Interpolation for all fifteen logics is known (Kuznets 2016; Fitting and Kuznets
2015, via nested sequents). The proof here follows the semantic route of
Blackburn, de Rijke and Venema instead.
-/

import ModalLogic.Metatheory.Makinson
import ModalLogic.Metatheory.Separation
import ModalLogic.Metatheory.BethS5

open Classical
open Modal
open BasicModal
open BasicModal.ProofK

noncomputable section

namespace CubeInterpolation

open CubeSeparation

/-!
## § 1. Canonical frame conditions for arbitrary axiom sets

`canonical_refl_of_T` and `canonical_trans_of_4` are in `Makinson.lean`.
-/

/-- **Symmetry of the canonical frame** for any `AX ⊇ KBAxioms`. -/
theorem canonical_symm_of_B (AX : Ctx) (hB : KBAxioms ⊆ AX) :
    ∀ (w₁ w₂ : World AX),
      (canonicalFrame AX).rel w₁ w₂ → (canonicalFrame AX).rel w₂ w₁ := by
  intro w₁ w₂ hrel₁₂ ψ hbox_ψ_w₂
  by_contra hψ_notin_w₁
  have hneg_ψ_w₁ : World.mem (∼ψ) w₁ := (World.not_mem_iff w₁ ψ).mp hψ_notin_w₁
  have hbox_dia_neg : World.mem (□(◇(∼ψ))) w₁ :=
    World.derives w₁ hneg_ψ_w₁ (hyp (hB ⟨∼ψ, rfl⟩))
  have hdia_neg_w₂ : World.mem (◇(∼ψ)) w₂ := hrel₁₂ (◇(∼ψ)) hbox_dia_neg
  have hnot_box_w₂ : World.mem (∼(□ψ)) w₂ :=
    World.derives w₂ hdia_neg_w₂ dia_neg_to_not_box
  exact World.no_contradiction w₂ (□ψ) ⟨hbox_ψ_w₂, hnot_box_w₂⟩

/-- **Euclideanness of the canonical frame** for any `AX ⊇ K5Axioms`. -/
theorem canonical_eucl_of_5 (AX : Ctx) (h5 : K5Axioms ⊆ AX) :
    ∀ (w₁ w₂ w₃ : World AX),
      (canonicalFrame AX).rel w₁ w₂ → (canonicalFrame AX).rel w₁ w₃ →
      (canonicalFrame AX).rel w₂ w₃ := by
  intro w₁ w₂ w₃ hrel₁₂ hrel₁₃ ψ hbox_w₂
  by_contra hψ_notin_w₃
  have hneg_ψ_w₃ : World.mem (∼ψ) w₃ := (World.not_mem_iff w₃ ψ).mp hψ_notin_w₃
  by_cases hBoxW1 : World.mem (□ψ) w₁
  · exact World.no_contradiction w₃ ψ ⟨hrel₁₃ ψ hBoxW1, hneg_ψ_w₃⟩
  · have hnot_box_w₁ : World.mem (∼(□ψ)) w₁ := (World.not_mem_iff w₁ (□ψ)).mp hBoxW1
    have hdia_neg : World.mem (◇(∼ψ)) w₁ :=
      World.derives w₁ hnot_box_w₁ not_box_to_dia_neg
    have hbox_dia_neg_w₁ : World.mem (□(◇(∼ψ))) w₁ :=
      World.derives w₁ hdia_neg (hyp (h5 ⟨∼ψ, rfl⟩))
    have hdia_neg_w₂ : World.mem (◇(∼ψ)) w₂ := hrel₁₂ (◇(∼ψ)) hbox_dia_neg_w₁
    have hnot_box_w₂ : World.mem (∼(□ψ)) w₂ :=
      World.derives w₂ hdia_neg_w₂ dia_neg_to_not_box
    exact World.no_contradiction w₂ (□ψ) ⟨hbox_w₂, hnot_box_w₂⟩

/-- **Seriality of the canonical frame** for any `AX ⊇ KDAxioms`. -/
theorem canonical_serial_of_D (AX : Ctx) (hD : KDAxioms ⊆ AX) :
    ∀ (w : World AX), ∃ w', (canonicalFrame AX).rel w w' := by
  intro w'
  have hcons_box : ax_consist AX {ψ | World.mem (□ψ) w'} := by
    intro L hall
    by_contra hcontra
    rw [fin_ax_consist] at hcontra
    push_neg at hcontra
    have hall_boxed : ∀ ψ ∈ L, World.mem (□ψ) w' := hall
    have hbox_bot : ProofK AX (fin_conj (L.map (□·)) ⊃ □⊥ₘ) := by
      have h1 : ProofK AX (fin_conj (L.map (□·)) ⊃ □(fin_conj L)) := fin_conj_boxn
      have h2 : ProofK AX (∼(fin_conj L)) := hcontra
      have h3 : ProofK AX (□(fin_conj L) ⊃ □⊥ₘ) := box_mono h2
      exact cut h1 h3
    have hall_in_w' : ∀ χ ∈ L.map (□·), World.mem χ w' := by
      intro χ hmem
      rw [List.mem_map] at hmem
      obtain ⟨ψ, hψ_in, rfl⟩ := hmem
      exact hall_boxed ψ hψ_in
    have hbox_bot_in : World.mem (□⊥ₘ) w' := World.proves w' hall_in_w' hbox_bot
    have hD' : ProofK AX (□⊥ₘ ⊃ ◇⊥ₘ) := hyp (hD ⟨⊥ₘ, rfl⟩)
    have hdia_bot : World.mem (◇⊥ₘ) w' := World.derives w' hbox_bot_in hD'
    have hbox_top : World.mem (□(∼⊥ₘ)) w' := by
      apply World.proves w' (L := []) (fun _ h => by cases h)
      simp [fin_conj]
      exact k_intro (nec prtrue)
    have : ¬World.mem (□(∼⊥ₘ)) w' := (World.not_mem_iff w' (□(∼⊥ₘ))).mpr hdia_bot
    exact this hbox_top
  let w'' := extendToMaximal {ψ | World.mem (□ψ) w'} hcons_box
  exact ⟨⟨w''.val, w''.property.1⟩, fun ψ hbox => w''.property.2 hbox⟩

/-!
## § 2. Products preserve Euclideanness and seriality

Reflexivity, symmetry and transitivity are in `InterpolationS5.lean`.
-/

/-- The product frame of two Euclidean frames is Euclidean. -/
theorem productFrame_euclidean {F₁ F₂ : Frame.{0}}
    {Z : F₁.states → F₂.states → Prop}
    (he₁ : ∀ x y z, F₁.rel x y → F₁.rel x z → F₁.rel y z)
    (he₂ : ∀ x y z, F₂.rel x y → F₂.rel x z → F₂.rel y z) :
    ∀ x y z : (productFrame F₁ F₂ Z).states,
      (productFrame F₁ F₂ Z).rel x y → (productFrame F₁ F₂ Z).rel x z →
      (productFrame F₁ F₂ Z).rel y z := by
  exact fun _ _ _ h₁ h₂ => ⟨he₁ _ _ _ h₁.1 h₂.1, he₂ _ _ _ h₁.2 h₂.2⟩

/--
The product frame is serial if the first frame is serial and `Z` has the zig
property. The second frame need not be assumed serial.
-/
theorem productFrame_serial {F₁ F₂ : Frame.{0}}
    {Z : F₁.states → F₂.states → Prop}
    (hs₁ : ∀ w, ∃ u, F₁.rel w u)
    (hzig : ∀ w₁ w₂, Z w₁ w₂ → ∀ u₁, F₁.rel w₁ u₁ → ∃ u₂, F₂.rel w₂ u₂ ∧ Z u₁ u₂) :
    ∀ w : (productFrame F₁ F₂ Z).states, ∃ u, (productFrame F₁ F₂ Z).rel w u := by
  rintro ⟨⟨w₁, w₂⟩, hw⟩
  obtain ⟨u₁, hu₁⟩ := hs₁ w₁
  obtain ⟨u₂, hu₂, hZ⟩ := hzig w₁ w₂ hw u₁ hu₁
  exact ⟨⟨(u₁, u₂), hZ⟩, ⟨hu₁, hu₂⟩⟩

/-!
## § 3. Craig interpolation from three frame conditions
-/

/--
**Craig interpolation, generic form.** Let `C` be a class of frames such that
the canonical frame of `AX` is in `C`, `AX` is sound for `C`, and `C` is closed
under products linked by a relation with the zig property. Then `AX` has the
Craig interpolation property.

The proof is that of `syntactic_craig_interpolation_S5`, with the S5-specific
frame reasoning replaced by the three hypotheses.
-/
theorem craig_interpolation_of_frames (AX : Ctx) (C : Frame.{0} → Prop)
    (hcanon : C (canonicalFrame AX))
    (hsound : ∀ F : Frame.{0}, C F → Validates F AX)
    (hprod : ∀ (F : Frame.{0}) (Z : F.states → F.states → Prop), C F →
      (∀ w₁ w₂, Z w₁ w₂ → ∀ u₁, F.rel w₁ u₁ → ∃ u₂, F.rel w₂ u₂ ∧ Z u₁ u₂) →
      C (productFrame F F Z))
    (φ ψ : Form) (h : ProofK AX (φ ⊃ ψ)) :
    ∃ θ : Form, ProofK AX (φ ⊃ θ) ∧ ProofK AX (θ ⊃ ψ) ∧
      vars θ ⊆ vars φ ∩ vars ψ := by
  convert Classical.byContradiction _
  intro h_contra
  set V := vars φ ∩ vars ψ
  set SigmaSet := {χ : Form | vars χ ⊆ V ∧ ProofK AX (φ ⊃ χ)} ∪ {∼ψ}
  by_cases h_consistent : ax_consist AX SigmaSet
  · -- Case 1: SigmaSet is consistent → build countermodel
    obtain ⟨w₂, hw₂⟩ : ∃ w₂ : World AX,
        ∼ψ ∈ w₂.val ∧ ∀ χ : Form, vars χ ⊆ V → ProofK AX (φ ⊃ χ) → χ ∈ w₂.val := by
      have := lindenbaum AX SigmaSet h_consistent
      obtain ⟨Γ', hΓ₁, hΓ₂⟩ := this; use ⟨Γ', hΓ₁⟩; aesop
    -- Build w₁ with φ and V-agreement with w₂
    have h_delta_consistent : ax_consist AX
        ({φ} ∪ {χ : Form | vars χ ⊆ V ∧ χ ∈ w₂.val}) := by
      intro L hL hL'
      obtain ⟨L', hL'_subset, hL'_proof⟩ : ∃ L' : List Form,
          (∀ ψ ∈ L', ψ ∈ {χ : Form | vars χ ⊆ V ∧ χ ∈ w₂.val}) ∧
          ProofK AX (fin_conj L' ⊃ (φ ⊃ ⊥ₘ)) := by
        exact five_helper AX {χ | vars χ ⊆ V ∧ χ ∈ w₂.val} φ L ⊥ₘ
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
    obtain ⟨w₁, hw₁⟩ : ∃ w₁ : World AX,
        φ ∈ w₁.val ∧ ∀ χ : Form, vars χ ⊆ V → (χ ∈ w₁.val ↔ χ ∈ w₂.val) := by
      obtain ⟨w₁, hw₁⟩ : ∃ w₁ : World AX,
          {φ} ∪ {χ : Form | vars χ ⊆ V ∧ χ ∈ w₂.val} ⊆ w₁.val := by
        have := lindenbaum AX _ h_delta_consistent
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
    have h_forces_w1 : forces (canonicalFrame AX) canonicalVal w₁ φ := by
      exact truthLemma AX w₁ φ |>.2 hw₁.1
    have h_forces_w2 : ¬forces (canonicalFrame AX) canonicalVal w₂ ψ := by
      rw [truthLemma]
      exact fun h => World.no_contradiction w₂ ψ ⟨h, hw₂.1⟩
    -- V-bisimulation
    set Z := fun (w₁ w₂ : World AX) => ∀ χ : Form, vars χ ⊆ V → (χ ∈ w₁.val ↔ χ ∈ w₂.val)
    have h_bisimulation : VBisimulation (canonicalFrame AX)
        (canonicalFrame AX) canonicalVal canonicalVal V Z := by
      constructor
      · intro w₁ w₂ hZ n hn
        specialize hZ (Form.var n); simp_all [canonicalVal]
        exact hZ (by simpa [vars] using hn)
      · intros w₁ w₂ hZ v₁' hv₁'
        apply canonical_V_zig_AX AX V w₁ w₂ hZ v₁' hv₁'
      · intros w₁ w₂ hZ v₂' hv₂'
        obtain ⟨v₁', hv₁', hv₁'Z⟩ := canonical_V_zag_AX AX V w₁ w₂ hZ v₂' hv₂'
        use v₁'; exact ⟨hv₁', hv₁'Z⟩
    -- Product model
    have h_product_forces_w1 :
        forces (productFrame (canonicalFrame AX) (canonicalFrame AX) Z)
          (productVal (canonicalFrame AX) (canonicalFrame AX) Z
            canonicalVal canonicalVal (vars φ))
          ⟨(w₁, w₂), hw₁.2⟩ φ := by
      apply (product_preserves_left_zig h_bisimulation.zig φ
        (by exact Finset.Subset.refl _) w₁ w₂ hw₁.2).mpr h_forces_w1
    have h_product_forces_w2 :
        ¬forces (productFrame (canonicalFrame AX) (canonicalFrame AX) Z)
          (productVal (canonicalFrame AX) (canonicalFrame AX) Z
            canonicalVal canonicalVal (vars φ))
          ⟨(w₁, w₂), hw₁.2⟩ ψ := by
      rw [product_preserves_right_V]
      exact h_forces_w2
      exact fun w₁ w₂ a n a_1 => h_bisimulation.atoms w₁ w₂ a n a_1
      · exact fun w₁ w₂ h u₂ hu₂ => by
          obtain ⟨u₁, hu₁, hu₁'⟩ := h_bisimulation.zag w₁ w₂ h u₂ hu₂
          exact ⟨u₁, hu₁, hu₁'⟩
      · exact fun n hn₁ hn₂ => Finset.mem_inter.mpr ⟨hn₂, hn₁⟩
    -- Apply soundness to the product frame: it satisfies `C`, so it validates `AX`
    have hC_prod := hprod _ Z hcanon h_bisimulation.zig
    apply h_product_forces_w2
    have hsnd := soundness AX (φ ⊃ ψ) h
    apply hsnd
    · intro ax x hax
      exact hsound _ hC_prod ax hax _ x
    · exact h_product_forces_w1
  · -- Case 2: SigmaSet is inconsistent → extract interpolant
    obtain ⟨L', hL'⟩ : ∃ L' : List Form,
        (∀ ψ ∈ L', ψ ∈ {χ : Form | vars χ ⊆ V ∧ ProofK AX (φ ⊃ χ)}) ∧
        ProofK AX (fin_conj L' ⊃ (∼ψ ⊃ ⊥ₘ)) := by
      exact five AX {χ | vars χ ⊆ V ∧ ProofK AX (φ ⊃ χ)} (¬ₘψ) h_consistent
    have h_fin_conj_L'_implies_psi : ProofK AX (fin_conj L' ⊃ ψ) := by
      apply cut hL'.right; apply dne
    refine' h_contra ⟨fin_conj L', _, _, _⟩ <;> simp_all
    · apply phi_implies_fin_conj
      exact fun χ hχ => hL'.1 χ hχ |>.2
    · exact vars_fin_conj_of_all L' V fun χ hχ => hL'.1 χ hχ |>.1

/-!
## § 4. Completeness from the canonical frame
-/

/--
**Completeness, generic form.** If the canonical frame of `AX` is in `C`, then
every formula valid on all frames in `C` is provable from `AX`.
-/
theorem completeness_of_canonical (AX : Ctx) (C : Frame.{0} → Prop)
    (hcanon : C (canonicalFrame AX)) (φ : Form)
    (hvalid : ∀ (F : Frame.{0}) (v : ℕ → F.states → Prop), C F → ∀ w, forces F v w φ) :
    ProofK AX φ := by
  by_contra hnot
  by_cases hcons : ax_consist AX ((∅ : Ctx) ∪ {∼φ})
  · obtain ⟨Γ', hmax, hsub⟩ := lindenbaum AX _ hcons
    let w : World AX := ⟨Γ', hmax⟩
    have hneg : World.mem (∼φ) w := hsub (Set.mem_union_right _ (Set.mem_singleton _))
    have hφ : World.mem φ w :=
      (truthLemma AX w φ).mp (hvalid (canonicalFrame AX) canonicalVal hcanon w)
    exact World.no_contradiction w φ ⟨hφ, hneg⟩
  · obtain ⟨L', hL'⟩ := five AX (∅ : Ctx) (∼φ) hcons
    have h1 : ProofK AX (fin_conj L' ⊃ φ) := cut hL'.2 dne
    have h2 : ProofK AX (∼⊥ₘ ⊃ fin_conj L') :=
      phi_implies_fin_conj _ L' (fun χ hχ => by
        have h0 := hL'.1 χ hχ
        simp at h0)
    exact hnot (mp (cut h2 h1) prtrue)

/-!
## § 5. The fifteen cube logics

Each axiom is paired with its frame condition. A logic `L` holds on a frame if
the frame satisfies the conditions of `L`'s own axioms (the table `own` of
`Separation.lean`).
-/

/-- The axiom set of each of the five axioms. -/
def axCtx : Ax → Ctx
  | .T => TAxioms
  | .B => KBAxioms
  | .four => K4Axioms
  | .D => KDAxioms
  | .five => K5Axioms

/-- The frame condition of each of the five axioms. -/
def FrameCond : Ax → Frame.{0} → Prop
  | .T, F => ∀ w, F.rel w w
  | .B, F => ∀ w₁ w₂, F.rel w₁ w₂ → F.rel w₂ w₁
  | .four, F => ∀ w₁ w₂ w₃, F.rel w₁ w₂ → F.rel w₂ w₃ → F.rel w₁ w₃
  | .D, F => ∀ w, ∃ u, F.rel w u
  | .five, F => ∀ x y z, F.rel x y → F.rel x z → F.rel y z

/-- `F` is an `L`-frame: it satisfies the frame condition of each of `L`'s own axioms. -/
def Holds (L : CubeLogic) (F : Frame.{0}) : Prop :=
  ∀ X : Ax, own L X = true → FrameCond X F

/-- Each own axiom of `L` belongs to `L`'s axiom set. -/
theorem own_sub {L : CubeLogic} {X : Ax} (h : own L X = true) : axCtx X ⊆ L.ctx := by
  cases L <;> cases X <;>
    first
    | exact absurd h (by decide)
    | (intro x hx
       simp only [CubeLogic.ctx, axCtx, TAxioms, KBAxioms, K4Axioms, KDAxioms, K5Axioms,
         KTBAxioms, S4Axioms, KB4Axioms, KDBAxioms, KD4Axioms, KD5Axioms, K45Axioms,
         KD45Axioms, S5Axioms, Set.mem_union, Set.mem_setOf_eq] at hx ⊢ <;>
       tauto)

/-- The canonical frame of each cube logic is a frame of that logic. -/
theorem holds_canonical (L : CubeLogic) : Holds L (canonicalFrame L.ctx) := by
  intro X hX
  cases X with
  | T => exact canonical_refl_of_T _ (own_sub hX)
  | B => exact canonical_symm_of_B _ (own_sub hX)
  | four => exact canonical_trans_of_4 _ (own_sub hX)
  | D => exact canonical_serial_of_D _ (own_sub hX)
  | five => exact canonical_eucl_of_5 _ (own_sub hX)

/-- Each cube logic is sound for its frames. -/
theorem validates_of_holds (L : CubeLogic) {F : Frame.{0}} (hF : Holds L F) :
    Validates F L.ctx := by
  cases L with
  | K => exact validates_empty
  | KT => exact validates_T (hF .T rfl)
  | KB => exact validates_B (hF .B rfl)
  | K4 => exact validates_4 (hF .four rfl)
  | K5 => exact validates_5 (hF .five rfl)
  | KD => exact validates_D (hF .D rfl)
  | KTB => exact (validates_T (hF .T rfl)).union (validates_B (hF .B rfl))
  | S4 => exact (validates_T (hF .T rfl)).union (validates_4 (hF .four rfl))
  | KB4 => exact (validates_B (hF .B rfl)).union (validates_4 (hF .four rfl))
  | KDB => exact (validates_D (hF .D rfl)).union (validates_B (hF .B rfl))
  | KD4 => exact (validates_D (hF .D rfl)).union (validates_4 (hF .four rfl))
  | KD5 => exact (validates_D (hF .D rfl)).union (validates_5 (hF .five rfl))
  | K45 => exact (validates_4 (hF .four rfl)).union (validates_5 (hF .five rfl))
  | KD45 =>
      exact ((validates_D (hF .D rfl)).union (validates_4 (hF .four rfl))).union
        (validates_5 (hF .five rfl))
  | S5 => exact (validates_T (hF .T rfl)).union (validates_5 (hF .five rfl))

/-- The frames of each cube logic are closed under products linked by a zig relation. -/
theorem holds_product (L : CubeLogic) {F₁ F₂ : Frame.{0}}
    {Z : F₁.states → F₂.states → Prop}
    (h₁ : Holds L F₁) (h₂ : Holds L F₂)
    (hzig : ∀ w₁ w₂, Z w₁ w₂ → ∀ u₁, F₁.rel w₁ u₁ → ∃ u₂, F₂.rel w₂ u₂ ∧ Z u₁ u₂) :
    Holds L (productFrame F₁ F₂ Z) := by
  intro X hX
  cases X with
  | T => exact productFrame_reflexive (Z := Z) (h₁ .T hX) (h₂ .T hX)
  | B => exact productFrame_symmetric (Z := Z) (h₁ .B hX) (h₂ .B hX)
  | four => exact productFrame_transitive (Z := Z) (h₁ .four hX) (h₂ .four hX)
  | D => exact productFrame_serial (Z := Z) (h₁ .D hX) hzig
  | five => exact productFrame_euclidean (Z := Z) (h₁ .five hX) (h₂ .five hX)

/-!
## § 6. Completeness and Craig interpolation for the fifteen logics
-/

/-- **Completeness for every cube logic**, uniformly in `L`. -/
theorem completeness_cube (L : CubeLogic) (φ : Form)
    (hvalid : ∀ (F : Frame.{0}) (v : ℕ → F.states → Prop), Holds L F → ∀ w, forces F v w φ) :
    ProofK L.ctx φ :=
  completeness_of_canonical L.ctx (Holds L) (holds_canonical L) φ hvalid

/-- **Craig interpolation for every cube logic.** -/
theorem craig_interpolation_cube (L : CubeLogic) (φ ψ : Form)
    (h : ProofK L.ctx (φ ⊃ ψ)) :
    ∃ θ : Form, ProofK L.ctx (φ ⊃ θ) ∧ ProofK L.ctx (θ ⊃ ψ) ∧
      vars θ ⊆ vars φ ∩ vars ψ :=
  craig_interpolation_of_frames L.ctx (Holds L) (holds_canonical L)
    (fun _ hF => validates_of_holds L hF)
    (fun _ _ hF hzig => holds_product L hF hF hzig) φ ψ h

/-- **Semantic Craig interpolation for every cube logic**: over the frames of `L`. -/
theorem semantic_craig_interpolation_cube (L : CubeLogic) (φ ψ : Form)
    (hvalid : ∀ (F : Frame.{0}) (v : ℕ → F.states → Prop), Holds L F →
      ∀ w, forces F v w φ → forces F v w ψ) :
    ∃ θ : Form, vars θ ⊆ vars φ ∩ vars ψ ∧
      (∀ (F : Frame.{0}) (v : ℕ → F.states → Prop), Holds L F →
        ∀ w, forces F v w φ → forces F v w θ) ∧
      (∀ (F : Frame.{0}) (v : ℕ → F.states → Prop), Holds L F →
        ∀ w, forces F v w θ → forces F v w ψ) := by
  have h_syn : ProofK L.ctx (φ ⊃ ψ) := completeness_cube L (φ ⊃ ψ) hvalid
  obtain ⟨θ, h1, h2, hvars⟩ := craig_interpolation_cube L φ ψ h_syn
  refine ⟨θ, hvars, ?_, ?_⟩
  · intro F v hF w hφ
    exact (soundness L.ctx (φ ⊃ θ) h1) F v
      (fun ax x hax => validates_of_holds L hF ax hax v x) w hφ
  · intro F v hF w hθ
    exact (soundness L.ctx (θ ⊃ ψ) h2) F v
      (fun ax x hax => validates_of_holds L hF ax hax v x) w hθ

/-!
## § 7. Beth definability

Beth definability follows from interpolation as for K and S5. The renaming step
needs the axiom set to be closed under renaming variables.
-/

/-- An axiom set is closed under renaming a variable. -/
def SubstClosed (AX : Ctx) : Prop :=
  ∀ n m : ℕ, ∀ χ ∈ AX, subst χ n (Form.var m) ∈ AX

theorem SubstClosed.union {A B : Ctx} (hA : SubstClosed A) (hB : SubstClosed B) :
    SubstClosed (A ∪ B) := by
  intro n m χ hχ
  rcases (Set.mem_union _ _ _).mp hχ with h | h
  · exact Set.mem_union_left _ (hA n m χ h)
  · exact Set.mem_union_right _ (hB n m χ h)

theorem substClosed_empty : SubstClosed (∅ : Ctx) := by
  intro n m χ hχ
  simp at hχ

theorem substClosed_T : SubstClosed TAxioms := by
  intro n m χ hχ
  obtain ⟨ψ, rfl⟩ := hχ
  exact ⟨subst ψ n (Form.var m), rfl⟩

theorem substClosed_B : SubstClosed KBAxioms := by
  intro n m χ hχ
  obtain ⟨ψ, rfl⟩ := hχ
  exact ⟨subst ψ n (Form.var m), rfl⟩

theorem substClosed_4 : SubstClosed K4Axioms := by
  intro n m χ hχ
  obtain ⟨ψ, rfl⟩ := hχ
  exact ⟨subst ψ n (Form.var m), rfl⟩

theorem substClosed_D : SubstClosed KDAxioms := by
  intro n m χ hχ
  obtain ⟨ψ, rfl⟩ := hχ
  exact ⟨subst ψ n (Form.var m), rfl⟩

theorem substClosed_5 : SubstClosed K5Axioms := by
  intro n m χ hχ
  obtain ⟨ψ, rfl⟩ := hχ
  exact ⟨subst ψ n (Form.var m), rfl⟩

/-- The axiom set of each cube logic is closed under renaming variables. -/
theorem substClosed_ctx (L : CubeLogic) : SubstClosed L.ctx := by
  cases L with
  | K => exact substClosed_empty
  | KT => exact substClosed_T
  | KB => exact substClosed_B
  | K4 => exact substClosed_4
  | K5 => exact substClosed_5
  | KD => exact substClosed_D
  | KTB => exact substClosed_T.union substClosed_B
  | S4 => exact substClosed_T.union substClosed_4
  | KB4 => exact substClosed_B.union substClosed_4
  | KDB => exact substClosed_D.union substClosed_B
  | KD4 => exact substClosed_D.union substClosed_4
  | KD5 => exact substClosed_D.union substClosed_5
  | K45 => exact substClosed_4.union substClosed_5
  | KD45 => exact (substClosed_D.union substClosed_4).union substClosed_5
  | S5 => exact substClosed_T.union substClosed_5

/--
**Implicit definability over a frame class `C`**: two valuations on a frame in
`C` that agree on every variable other than `p` and both make `φ` true at `w`
agree on `p` at `w`.
-/
def ImplicitlyDefinedIn (C : Frame.{0} → Prop) (φ : Form) (p : ℕ) : Prop :=
  ∀ (F : Frame.{0}) (v₁ v₂ : ℕ → F.states → Prop) (w : F.states), C F →
    (∀ n, n ≠ p → ∀ u : F.states, v₁ n u ↔ v₂ n u) →
    forces F v₁ w φ → forces F v₂ w φ →
    (v₁ p w ↔ v₂ p w)

/-- **Explicit definability in `AX`**: some `θ` without `p` has `⊢_AX φ → (p ↔ θ)`. -/
def ExplicitlyDefinedIn (AX : Ctx) (φ : Form) (p : ℕ) : Prop :=
  ∃ θ : Form, p ∉ vars θ ∧ ProofK AX (φ ⊃ (Form.var p ⇔ θ))

/--
**Beth definability, generic form.** Under the hypotheses of
`craig_interpolation_of_frames`, and closure of `AX` under renaming variables,
implicit definability over `C` implies explicit definability in `AX`.
-/
theorem beth_of_frames (AX : Ctx) (C : Frame.{0} → Prop)
    (hcanon : C (canonicalFrame AX))
    (hsound : ∀ F : Frame.{0}, C F → Validates F AX)
    (hprod : ∀ (F : Frame.{0}) (Z : F.states → F.states → Prop), C F →
      (∀ w₁ w₂, Z w₁ w₂ → ∀ u₁, F.rel w₁ u₁ → ∃ u₂, F.rel w₂ u₂ ∧ Z u₁ u₂) →
      C (productFrame F F Z))
    (hsubst : SubstClosed AX) (φ : Form) (p : ℕ) :
    ImplicitlyDefinedIn C φ p → ExplicitlyDefinedIn AX φ p := by
  intro h_implicit
  obtain ⟨q, hq⟩ : ∃ q, q ∉ vars φ ∧ q ≠ p := exists_fresh (vars φ) p
  have h_step4 : ProofK AX ((φ & Form.var p) ⊃ (subst φ p (Form.var q) ⊃ Form.var q)) := by
    apply completeness_of_canonical AX C hcanon
    intro F v hC w hφp hφq
    have := h_implicit F v (fun n => if n = p then v q else v n) w hC
    clear hC
    simp_all [forces_subst_var]
  obtain ⟨θ, hθ1, hθ2, hθ3⟩ : ∃ θ : Form, ProofK AX ((φ & Form.var p) ⊃ θ) ∧
      ProofK AX (θ ⊃ (subst φ p (Form.var q) ⊃ Form.var q)) ∧
      vars θ ⊆ vars (φ & Form.var p) ∩ vars (subst φ p (Form.var q) ⊃ Form.var q) :=
    craig_interpolation_of_frames AX C hcanon hsound hprod _ _ h_step4
  have hθ4 : p ∉ vars θ := by
    intro hp; specialize hθ3 hp; simp_all [ vars ] ;
    have h_vars_subst : vars (subst φ p (Form.var q)) ⊆ (vars φ \ {p}) ∪ {q} := by
      exact vars_subst_var φ p q;
    have := h_vars_subst hθ3
    simp [Finset.mem_sdiff, Finset.mem_singleton] at this
    exact hq.2 this.symm
  have hθ5 : q ∉ vars θ := by
    intro hqθ; have := hθ3 hqθ; simp_all [ vars ] ;
  have hθ6 : ProofK AX (φ ⊃ (Form.var p ⊃ θ)) :=
    imp_switch (and_right_imp.mp hθ1)
  have hθ7 : ProofK AX (φ ⊃ (θ ⊃ Form.var p)) := by
    have h7 : ProofK AX (subst θ q (Form.var p) ⊃
        (subst (subst φ p (Form.var q)) q (Form.var p) ⊃ subst (Form.var q) q (Form.var p))) :=
      uniform_subst_var_closed q p (hsubst q p) hθ2
    have h8 : subst θ q (Form.var p) = θ := subst_not_in_vars θ q (Form.var p) hθ5
    have h9 : subst (subst φ p (Form.var q)) q (Form.var p) = φ :=
      subst_var_roundtrip φ p q hq.1 hq.2.symm
    have h10 : subst (Form.var q) q (Form.var p) = Form.var p := if_pos rfl
    rw [h8, h9, h10] at h7
    exact imp_switch h7
  exact ⟨θ, hθ4, combine_impl_to_iff hθ6 hθ7⟩

/-- **Beth definability for every cube logic.** -/
theorem beth_definability_cube (L : CubeLogic) (φ : Form) (p : ℕ) :
    ImplicitlyDefinedIn (Holds L) φ p → ExplicitlyDefinedIn L.ctx φ p :=
  beth_of_frames L.ctx (Holds L) (holds_canonical L)
    (fun _ hF => validates_of_holds L hF)
    (fun _ _ hF hzig => holds_product L hF hF hzig)
    (substClosed_ctx L) φ p

end CubeInterpolation

end
