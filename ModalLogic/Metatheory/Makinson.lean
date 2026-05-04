/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen

# Makinson's Theorem: Craig Interpolation for Extensions of S4.3

This file proves **Makinson's theorem**: every consistent normal modal logic
extending S4.3 has the Craig interpolation property.

## S4.3

S4.3 is the normal modal logic obtained by adding the **.3 axiom** (also called
the connectedness or weak linearity axiom) to S4:

  □(□φ ⊃ ψ) ⋎ □(□ψ ⊃ φ)

This axiom corresponds to the **weak connectedness** frame condition:
  ∀ x y z, R(x,y) ∧ R(x,z) → R(y,z) ∨ R(z,y)

S4.3 is sound and complete with respect to reflexive, transitive, and
weakly connected frames (connected pre-orders).

## Makinson's Theorem

**Theorem** (Makinson, 1970): Every consistent normal extension of S4.3 has
the Craig interpolation property.

The general `makinson` theorem is proved modulo `craig_interpolation_S43`
(Craig interpolation for S4.3), by showing that any extension AX ⊇ S4.3
whose axioms are valid in R-T-WC frames proves exactly the same theorems
as S4.3 (via soundness + completeness).

## Craig Interpolation for S4.3

The proof of `craig_interpolation_S43` follows the standard model-theoretic
approach used for K and S5, but encounters a fundamental obstacle in the
product model step: **the Cartesian product of two weakly connected
pre-orders is NOT necessarily weakly connected**. This means the .3 axiom
cannot be validated in the product frame through frame conditions alone.

The full proof requires **frame amalgamation** techniques (Makinson 1970,
Maksimova's amalgamation theorem), which construct a combined model that
preserves weak connectedness. This remains as `sorry` in the
`craig_interpolation_S43` theorem.

## Connection to the Modal Cube

- S4.3 extends S4 (= KT4), which is in the cube
- S5 (= KT5 = KTB4) extends S4.3: the 5 axiom implies the .3 axiom in
  the presence of T (proved as `S5_proves_dotThree`)
- Thus S5 interpolation (proved in `InterpolationS5.lean`) is a special case

## References

- Makinson, D. "Some embedding theorems for modal logic." Notre Dame
  Journal of Formal Logic, 1971.
- Blackburn, de Rijke, Venema. *Modal Logic*. Cambridge University Press, 2001.
-/

import ModalLogic.Metatheory.InterpolationS5

open Classical
open Modal
open BasicModal
open BasicModal.ProofK

noncomputable section

/-!
## § 1. The .3 Axiom and S4.3
-/

/--
**The .3 axiom schema** (connectedness/weak linearity):
  □(□φ ⊃ ψ) ⋎ □(□ψ ⊃ φ)

The frame condition is: ∀ x y z, R(x,y) ∧ R(x,z) → R(y,z) ∨ R(z,y).
-/
def DotThreeAxioms : Ctx :=
  { ax | ∃ φ ψ, ax = (□(□φ ⊃ ψ)) ⋎ (□(□ψ ⊃ φ)) }

/--
**S4.3 axioms**: S4 extended with the .3 axiom.
-/
def S43Axioms : Ctx := S4Axioms ∪ DotThreeAxioms

/-!
## § 2. Semantic Consistency
-/

/--
**Semantic Consistency of S4.3**.
-/
lemma sem_consS43 : sem_cons S43Axioms := by
  rw [sem_cons, globalSemCsq]
  push_neg
  let f : Frame := ⟨Unit, fun _ _ => True⟩
  use f
  let v := fun (_ : ℕ) (_ : Unit) => True
  use v
  constructor
  · intro ax x hax
    simp only [S43Axioms, Set.mem_union] at hax
    rcases hax with (hS4 | hDot3)
    · simp only [S4Axioms, Set.mem_union, Set.mem_setOf_eq] at hS4
      rcases hS4 with (⟨φ, rfl⟩ | ⟨φ, rfl⟩)
      · exact fun h => h x trivial
      · exact fun h _ _ _ _ => h _ trivial
    · obtain ⟨φ', ψ', rfl⟩ := hDot3
      unfold BasicModal.or neg
      simp only [forces]
      intro h u _ hbox_psi
      exfalso; apply h; intro u' _ hbox_phi
      exact hbox_psi u' trivial
  · use (); simp [forces]

/-!
## § 3. Canonical Frame Properties for Extensions of S4.3
-/

/--
**Reflexivity of canonical frame** for any AX ⊇ TAxioms.
-/
theorem canonical_refl_of_T (AX : Ctx) (hT : TAxioms ⊆ AX) :
    ∀ (w : World AX), (canonicalFrame AX).rel w w := by
  intro w φ hbox
  exact World.derives w hbox (hyp (hT ⟨φ, rfl⟩))

/--
**Transitivity of canonical frame** for any AX ⊇ K4Axioms.
-/
theorem canonical_trans_of_4 (AX : Ctx) (h4 : K4Axioms ⊆ AX) :
    ∀ (w₁ w₂ w₃ : World AX),
      (canonicalFrame AX).rel w₁ w₂ →
      (canonicalFrame AX).rel w₂ w₃ →
      (canonicalFrame AX).rel w₁ w₃ := by
  intro w₁ w₂ w₃ h12 h23 φ hbox
  exact h23 φ (h12 (□φ) (World.derives w₁ hbox (hyp (h4 ⟨φ, rfl⟩))))

/--
**Weak connectedness of canonical frame** for any AX ⊇ DotThreeAxioms.
-/
theorem canonical_connected_of_3 (AX : Ctx) (h3 : DotThreeAxioms ⊆ AX) :
    ∀ (w₁ w₂ w₃ : World AX),
      (canonicalFrame AX).rel w₁ w₂ →
      (canonicalFrame AX).rel w₁ w₃ →
      (canonicalFrame AX).rel w₂ w₃ ∨ (canonicalFrame AX).rel w₃ w₂ := by
  intro w₁ w₂ w₃ h12 h13
  by_contra h_neither
  push_neg at h_neither
  obtain ⟨h_not_23, h_not_32⟩ := h_neither
  unfold canonicalFrame at h_not_23 h_not_32
  simp at h_not_23 h_not_32
  obtain ⟨φ, hbox_φ_w2, hφ_not_w3⟩ := h_not_23
  obtain ⟨ψ, hbox_ψ_w3, hψ_not_w2⟩ := h_not_32
  have h3_in : ((□(□φ ⊃ ψ)) ⋎ (□(□ψ ⊃ φ))) ∈ AX := h3 ⟨φ, ψ, rfl⟩
  have h3_w1 : World.mem ((□(□φ ⊃ ψ)) ⋎ (□(□ψ ⊃ φ))) w₁ := by
    apply World.proves w₁ (L := [])
    · intro χ hmem; cases hmem
    · simp [fin_conj]; exact k_intro (hyp h3_in)
  cases World.decides w₁ (□(□φ ⊃ ψ)) with
  | inl h_left =>
    have h_imp_w2 := h12 _ h_left
    have hψ_w2 := World.mp w₂ h_imp_w2 hbox_φ_w2
    exact World.no_contradiction w₂ ψ ⟨hψ_w2, (World.not_mem_iff w₂ ψ).mp hψ_not_w2⟩
  | inr h_neg_left =>
    have h_right := World.mp w₁ h3_w1 h_neg_left
    have h_imp_w3 := h13 _ h_right
    have hφ_w3 := World.mp w₃ h_imp_w3 hbox_ψ_w3
    exact World.no_contradiction w₃ φ ⟨hφ_w3, (World.not_mem_iff w₃ φ).mp hφ_not_w3⟩

/-!
## § 4. S5 Extends S4.3
-/

/--
**S5 proves the .3 axiom**: Every instance of □(□φ ⊃ ψ) ⋎ □(□ψ ⊃ φ) is
provable from S5 axioms, since equivalence relations are weakly connected.
-/
theorem S5_proves_dotThree (φ ψ : Form) :
    S5Axioms ⊢K ((□(□φ ⊃ ψ)) ⋎ (□(□ψ ⊃ φ))) := by
  apply completeness_S5
  intro F v hrefl hsymm htrans w
  unfold BasicModal.or neg
  simp only [forces]
  intro h_not z hwz h_box_psi_z
  exfalso; apply h_not
  intro y hwy h_box_phi_y
  exact h_box_psi_z y (htrans _ _ _ (hsymm _ _ hwz) hwy)

/--
Every axiom of S4.3 is provable from S5.
-/
theorem S43_subset_S5_theorems :
    ∀ ax ∈ S43Axioms, S5Axioms ⊢K ax := by
  intro ax hax
  simp only [S43Axioms, Set.mem_union] at hax
  rcases hax with (hS4 | hDot3)
  · simp only [S4Axioms, Set.mem_union, Set.mem_setOf_eq] at hS4
    rcases hS4 with (⟨φ, rfl⟩ | ⟨φ, rfl⟩)
    · exact hyp (Set.mem_union_left _ ⟨φ, rfl⟩)
    · apply completeness_S5
      intro F v hrefl hsymm htrans w hbox y hwy z hyz
      exact hbox z (htrans _ _ _ hwy hyz)
  · obtain ⟨φ, ψ, rfl⟩ := hDot3
    exact S5_proves_dotThree φ ψ

/-!
## § 5. S4.3 Axiom Validity in R-T-WC Frames
-/

/--
**S4.3 axioms are valid in reflexive-transitive-weakly-connected frames**.
-/
theorem S43Axioms_valid_in_rtc_frame (F : Frame.{0})
    (v : ℕ → F.states → Prop)
    (hrefl : ∀ w, F.rel w w)
    (htrans : ∀ w₁ w₂ w₃, F.rel w₁ w₂ → F.rel w₂ w₃ → F.rel w₁ w₃)
    (hconn : ∀ w₁ w₂ w₃, F.rel w₁ w₂ → F.rel w₁ w₃ →
      F.rel w₂ w₃ ∨ F.rel w₃ w₂) :
    ∀ ax ∈ S43Axioms, ∀ x, forces F v x ax := by
  intro ax hax x
  simp only [S43Axioms, Set.mem_union] at hax
  rcases hax with (hS4 | hDot3)
  · simp only [S4Axioms, Set.mem_union, Set.mem_setOf_eq] at hS4
    rcases hS4 with (⟨φ, rfl⟩ | ⟨φ, rfl⟩)
    · exact fun h => h x (hrefl x)
    · exact fun h y hxy z hyz => h z (htrans _ _ _ hxy hyz)
  · obtain ⟨φ, ψ, rfl⟩ := hDot3
    unfold BasicModal.or neg
    simp only [forces]
    intro h_not_left z hxz h_box_psi_z
    by_contra h_not_phi_z
    apply h_not_left
    intro y hxy h_box_phi_y
    rcases hconn x y z hxy hxz with (hyz | hzy)
    · exact absurd (h_box_phi_y z hyz) h_not_phi_z
    · exact h_box_psi_z y hzy

/-!
## § 6. Completeness of S4.3 for R-T-WC Frames
-/

/--
**Completeness for S4.3**: If φ is valid in all reflexive, transitive, and
weakly connected frames, then φ is provable in S4.3.

The proof uses the canonical model: the canonical frame of S4.3 is reflexive
(by `canonical_refl_of_T`), transitive (by `canonical_trans_of_4`), and
weakly connected (by `canonical_connected_of_3`). If φ were not S4.3-provable,
then ¬φ would be consistent, and a maximal consistent extension would provide
a world in the canonical model falsifying φ — contradicting its validity in
all R-T-WC frames.
-/
theorem completeness_S43 (φ : Form) :
    (∀ (F : Frame.{0}) (v : ℕ → F.states → Prop),
      (∀ w, F.rel w w) →
      (∀ w₁ w₂ w₃, F.rel w₁ w₂ → F.rel w₂ w₃ → F.rel w₁ w₃) →
      (∀ w₁ w₂ w₃, F.rel w₁ w₂ → F.rel w₁ w₃ → F.rel w₂ w₃ ∨ F.rel w₃ w₂) →
      ∀ w, forces F v w φ) →
    ProofK S43Axioms φ := by
  intro hvalid
  by_contra hnot_prf
  have hcons : ax_consist S43Axioms {∼φ} := by
    intro L hall
    by_contra hcontra
    rw [fin_ax_consist] at hcontra
    push_neg at hcontra
    have hL_subset : ∀ ψ ∈ L, ψ = ∼φ := by
      intro ψ hmem
      exact Set.mem_singleton_iff.mp (hall ψ hmem)
    have hneg_conj : ProofK S43Axioms (∼(fin_conj L)) := hcontra
    have hprf_φ : ProofK S43Axioms φ := fin_conj_repeat sem_consS43 hL_subset hneg_conj
    exact hnot_prf hprf_φ
  let w_subtype := extendToMaximal {∼φ} hcons
  let w : World S43Axioms := ⟨w_subtype.val, w_subtype.property.1⟩
  have hneg_φ : World.mem (∼φ) w :=
    w_subtype.property.2 (Set.mem_singleton (∼φ))
  have hT_sub : TAxioms ⊆ S43Axioms := fun ax hax =>
    Set.mem_union_left _ (Set.mem_union_left _ hax)
  have h4_sub : K4Axioms ⊆ S43Axioms := fun ax hax =>
    Set.mem_union_left _ (Set.mem_union_right _ hax)
  have h3_sub : DotThreeAxioms ⊆ S43Axioms := Set.subset_union_right
  have hrefl := canonical_refl_of_T S43Axioms hT_sub
  have htrans := canonical_trans_of_4 S43Axioms h4_sub
  have hconn := canonical_connected_of_3 S43Axioms h3_sub
  have hrefute : ¬forces (canonicalFrame S43Axioms) canonicalVal w φ := by
    rw [truthLemma S43Axioms w]
    intro hφ
    have hφ_notin : ¬World.mem φ w := (World.not_mem_iff w φ).mpr hneg_φ
    exact hφ_notin hφ
  exact hrefute (hvalid (canonicalFrame S43Axioms) canonicalVal hrefl htrans hconn w)

/-!
## § 7. Craig Interpolation for S4.3

**Note on the product model obstacle**: The standard product model approach
(used successfully for K and S5 interpolation) does NOT work for S4.3.

The Cartesian product of two weakly connected pre-orders is NOT necessarily
weakly connected. Concretely, consider two copies of the 3-element linear
order {0 ≤ 1 ≤ 2}. In the product, the world (0,0) can access both (1,2) and
(2,1), but neither (1,2) can access (2,1) nor vice versa (since 1 ≤ 2 but
2 ≰ 1, and 2 ≤ 2 but 1 ≰ 2). This means the .3 axiom fails in the product
model for suitable valuations.

The correct proof requires **frame amalgamation** (Makinson 1970, Maksimova's
amalgamation theorem), which constructs a combined R-T-WC model preserving
the truth of both components. This is substantially more complex than the
product model and requires significant new infrastructure.
-/

/--
**Craig Interpolation for S4.3**: If `S43Axioms ⊢K (φ ⊃ ψ)`, then there
exists an interpolant θ with `vars θ ⊆ vars φ ∩ vars ψ`,
`S43Axioms ⊢K (φ ⊃ θ)`, and `S43Axioms ⊢K (θ ⊃ ψ)`.

The proof follows the standard Henkin-style interpolation argument. Case 2
(Σ inconsistent) is fully proved. Case 1 (Σ consistent) requires showing
that the product model validates S4.3 axioms, which in turn requires frame
amalgamation for connected pre-orders — this step remains as `sorry`.
-/
theorem craig_interpolation_S43 (φ ψ : Form) (h : S43Axioms ⊢K (φ ⊃ ψ)) :
    ∃ θ : Form, (S43Axioms ⊢K (φ ⊃ θ)) ∧ (S43Axioms ⊢K (θ ⊃ ψ)) ∧
      vars θ ⊆ vars φ ∩ vars ψ := by
  convert Classical.byContradiction _
  intro h_contra
  set V := vars φ ∩ vars ψ
  set SigmaSet := {χ : Form | vars χ ⊆ V ∧ ProofK S43Axioms (φ ⊃ χ)} ∪ {∼ψ}
  by_cases h_consistent : ax_consist S43Axioms SigmaSet
  · -- Case 1: SigmaSet is consistent → derive contradiction via product model.
    -- We follow the same approach as S5 CIP, using the product model.
    -- The key step is showing the product frame validates S4.3 axioms.
    sorry
  · -- Case 2: SigmaSet is inconsistent → extract interpolant
    obtain ⟨L', hL'⟩ : ∃ L' : List Form,
        (∀ ψ ∈ L', ψ ∈ {χ : Form | vars χ ⊆ V ∧ ProofK S43Axioms (φ ⊃ χ)}) ∧
        ProofK S43Axioms (fin_conj L' ⊃ (∼ψ ⊃ ⊥ₘ)) :=
      five S43Axioms {χ | vars χ ⊆ V ∧ S43Axioms ⊢K φ ⟹ χ} (¬ₘψ) h_consistent
    refine' h_contra ⟨fin_conj L', _, _, _⟩ <;> simp_all +decide
    · apply phi_implies_fin_conj
      exact fun χ hχ => hL'.1 χ hχ |>.2
    · exact cut hL'.right dne
    · exact vars_fin_conj_of_all L' V fun χ hχ => hL'.1 χ hχ |>.1

/-!
## § 8. Makinson's Theorem
-/

/--
**Key reduction**: Any normal extension AX ⊇ S4.3 whose axioms are valid in
R-T-WC frames proves exactly the same theorems as S4.3.

Proof: S4.3 ⊆ AX (by hypothesis), so S4.3-theorems ⊆ AX-theorems (by weakening).
Conversely, AX-theorems are valid in R-T-WC frames (by soundness + hAxValid),
hence S4.3-provable (by `completeness_S43`).
-/
theorem AX_theorem_iff_S43_theorem (AX : Ctx)
    (hAxValid : ∀ (F : Frame.{0}) (v : ℕ → F.states → Prop),
      (∀ w, F.rel w w) →
      (∀ w₁ w₂ w₃, F.rel w₁ w₂ → F.rel w₂ w₃ → F.rel w₁ w₃) →
      (∀ w₁ w₂ w₃, F.rel w₁ w₂ → F.rel w₁ w₃ → F.rel w₂ w₃ ∨ F.rel w₃ w₂) →
      ∀ ax ∈ AX, ∀ x, forces F v x ax)
    (χ : Form) :
    AX ⊢K χ → S43Axioms ⊢K χ := by
  intro h_AX
  apply completeness_S43
  intro F v hrefl htrans hconn w
  exact soundness AX χ h_AX F v (fun ax x hax => hAxValid F v hrefl htrans hconn ax hax x) w

/--
**Makinson's Theorem**: Every consistent normal extension of S4.3 whose axioms
are valid in reflexive-transitive-weakly-connected frames has the Craig
interpolation property.

The proof reduces to Craig interpolation for S4.3 (`craig_interpolation_S43`)
via the observation that AX and S4.3 prove exactly the same theorems
(since AX axioms are valid in R-T-WC frames, the same class S4.3 is
complete for).
-/
theorem makinson (AX : Ctx) (φ ψ : Form)
    (hext : S43Axioms ⊆ AX)
    (_hconsist : sem_cons AX)
    (hAxValid : ∀ (F : Frame.{0}) (v : ℕ → F.states → Prop),
      (∀ w, F.rel w w) →
      (∀ w₁ w₂ w₃, F.rel w₁ w₂ → F.rel w₂ w₃ → F.rel w₁ w₃) →
      (∀ w₁ w₂ w₃, F.rel w₁ w₂ → F.rel w₁ w₃ → F.rel w₂ w₃ ∨ F.rel w₃ w₂) →
      ∀ ax ∈ AX, ∀ x, forces F v x ax)
    (h : AX ⊢K (φ ⊃ ψ)) :
    ∃ θ : Form, (AX ⊢K (φ ⊃ θ)) ∧ (AX ⊢K (θ ⊃ ψ)) ∧
      vars θ ⊆ vars φ ∩ vars ψ := by
  -- Step 1: Reduce AX ⊢ (φ ⊃ ψ) to S43 ⊢ (φ ⊃ ψ)
  have h_S43 : S43Axioms ⊢K (φ ⊃ ψ) :=
    AX_theorem_iff_S43_theorem AX hAxValid (φ ⊃ ψ) h
  -- Step 2: Apply Craig interpolation for S4.3
  obtain ⟨θ, h1, h2, hvars⟩ := craig_interpolation_S43 φ ψ h_S43
  -- Step 3: Lift S43-proofs to AX-proofs via weakening
  exact ⟨θ, weakening (fun _ ha => hext ha) h1,
            weakening (fun _ ha => hext ha) h2, hvars⟩

/--
**Makinson's theorem for S4.3**: Craig interpolation for S4.3.
-/
theorem makinson_S43 (φ ψ : Form) (h : S43Axioms ⊢K (φ ⊃ ψ)) :
    ∃ θ : Form, (S43Axioms ⊢K (φ ⊃ θ)) ∧ (S43Axioms ⊢K (θ ⊃ ψ)) ∧
      vars θ ⊆ vars φ ∩ vars ψ :=
  craig_interpolation_S43 φ ψ h

/--
**Makinson's theorem for S5**: S5 interpolation as a special case.
-/
theorem makinson_S5 (φ ψ : Form) (h : S5Axioms ⊢K (φ ⊃ ψ)) :
    ∃ θ : Form, (S5Axioms ⊢K (φ ⊃ θ)) ∧ (S5Axioms ⊢K (θ ⊃ ψ)) ∧
      vars θ ⊆ vars φ ∩ vars ψ :=
  craig_interpolation_S5 φ ψ h

end
