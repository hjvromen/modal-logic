/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen

# S4.3 has no Craig interpolation — a machine-checked witness

This file exhibits a concrete witness for the failure of the Craig interpolation
property in S4.3, following Maksimova (1982).

## The witness

We use four propositional variables: `p1 = var 0`, `p2 = var 1` (the *shared*
vocabulary), and `q1 = var 2`, `q2 = var 3` (private to the antecedent and
consequent respectively). The witnessing implication is `φ ⊃ ψ`, where

  φ = A(p1,p2,q1) = □( (p1 ⊃ □q1) ⋏ (□(p2 ⊃ □q1) ⊃ □q1) ⋏ (□q1 ⊃ p1 ⋎ p2) )

  ψ = B(p1,p2,q2) = □( (p2 ⊃ □q2) ⋏ (□(p1 ⊃ □q2) ⊃ □q2) ⋏ (□q2 ⊃ p1 ⋎ p2) ) ⊃ (p1 ⋎ p2)

(see Maksimova 1982, Theorem 1 / Lemma 1). Here `vars φ ∩ vars ψ = {p1, p2}`.

## Strategy

  (A) VALIDITY.      `S43Axioms ⊢K (φ ⊃ ψ)`  — `phi_implies_psi`, via
                     `completeness_S43` and the semantic argument of Maksimova's
                     Lemma 1 (uses reflexivity, transitivity, weak connectedness).

  (C) NO INTERPOLANT. We refute the existence of an interpolant `θ` over the
      shared vocabulary `{p1, p2}` *semantically*, via a V-bisimulation, where
      `V = {0, 1} = {p1, p2}`.  We build two finite S4.3 models over the single
      frame `witnessFrame` (the cluster chain `{0} < {1} < {2} < {3,4}`):

        * `M₁` (valuation `val₁`) with `M₁, 0 ⊨ φ`,
        * `M₂` (valuation `val₂`) with `M₂, 0 ⊭ ψ`,

      linked by a `{p1,p2}`-bisimulation `Z` with `Z 0 0`.  By the product-model
      preservation lemmas (`product_preserves_left_zig`,
      `product_preserves_right_V`), any `θ` over `{p1,p2}` is forced at `0` in
      `M₁` iff in `M₂`.  An interpolant would be forced in `M₁` (from `⊢ φ ⊃ θ`
      and `M₁,0 ⊨ φ`) yet refuted in `M₂` (from `⊢ θ ⊃ ψ` and `M₂,0 ⊭ ψ`) — a
      contradiction.

The two finite models, the frame conditions, and the bisimulation conditions are
all verified by computation (`decide`) on the explicit finite model, using the
Boolean forcing evaluator `bForces` and its correctness `bForces_iff_forces`.

## References

- Maksimova, L.L. "Failure of the interpolation property in modal counterparts
  of Dummett's logic." Algebra and Logic 21(6) (1982), 690–694.
-/

import ModalLogic.Metatheory.Makinson
import ModalLogic.Metatheory.Interpolation
import ModalLogic.Semantics.Decidability

open Modal
open BasicModal
open BasicModal.ProofK

noncomputable section

namespace S43NoInterpolation

/-! ## § 0. Variable names for the witness -/

/-- Shared variable 1. -/
def p1 : Form := Form.var 0
/-- Shared variable 2. -/
def p2 : Form := Form.var 1
/-- Private to the antecedent. -/
def q1 : Form := Form.var 2
/-- Private to the consequent. -/
def q2 : Form := Form.var 3

/-! ## § 1. The witness (Maksimova 1982, Lemma 1) -/

/-- `φ = A(p1,p2,q1)`. -/
def WitnessLeft  : Form :=
  □ ((p1 ⊃ □ q1) & (□ (p2 ⊃ □ q1) ⊃ □ q1) & (□ q1 ⊃ p1 ⋎ p2))

/-- `ψ = B(p1,p2,q2)`. -/
def WitnessRight : Form :=
  □ ((p2 ⊃ □ q2) & (□ (p1 ⊃ □ q2) ⊃ □ q2) & (□ q2 ⊃ p1 ⋎ p2)) ⊃ (p1 ⋎ p2)

local notation "φ" => WitnessLeft
local notation "ψ" => WitnessRight

/-- The shared vocabulary `{p1, p2} = {0, 1}`. -/
def Vshared : Finset ℕ := {0, 1}

/-! ## § 2. The single finite frame and the two valuations

`witnessFrame` is the reflexive-transitive-weakly-connected (S4.3) frame on
`Fin 5` given by the cluster chain `{0} < {1} < {2} < {3,4}`: world `x` accesses
world `y` iff `lvl x ≤ lvl y`, where `lvl = [0,1,2,3,3]`. -/

/-- Cluster level of each world. -/
def lvl : Fin 5 → Nat := ![0, 1, 2, 3, 3]

/-- Boolean accessibility relation. -/
def relB : Fin 5 → Fin 5 → Bool := fun i j => decide (lvl i ≤ lvl j)

/-- The S4.3 frame underlying both models. -/
abbrev witnessFrame : Frame.{0} := ⟨Fin 5, fun i j => relB i j = true⟩

/-- Boolean valuation of `M₁`: `p1 = {3}`, `p2 = {2,4}`, `q1 = {3,4}`, `q2 = ∅`. -/
def v1 : Nat → Fin 5 → Bool
  | 0, w => decide (w = 3)
  | 1, w => decide (w = 2 ∨ w = 4)
  | 2, w => decide (w = 3 ∨ w = 4)
  | _, _ => false

/-- Boolean valuation of `M₂`: `p1 = {1,3}`, `p2 = {2,4}`, `q1 = ∅`, `q2 = {2,3,4}`. -/
def v2 : Nat → Fin 5 → Bool
  | 0, w => decide (w = 1 ∨ w = 3)
  | 1, w => decide (w = 2 ∨ w = 4)
  | 3, w => decide (w = 2 ∨ w = 3 ∨ w = 4)
  | _, _ => false

/-- Valuation of model `M₁`. -/
abbrev val₁ : ℕ → witnessFrame.states → Prop := fun k w => v1 k w = true
/-- Valuation of model `M₂`. -/
abbrev val₂ : ℕ → witnessFrame.states → Prop := fun k w => v2 k w = true

/-- Evaluation point of `M₁`. -/
abbrev w₁ : witnessFrame.states := 0
/-- Evaluation point of `M₂`. -/
abbrev w₂ : witnessFrame.states := 0

/-! ## § 3. Frame is S4.3 (reflexive, transitive, weakly connected) -/

theorem witnessFrame_refl : ∀ x, witnessFrame.rel x x := by
  show ∀ x : Fin 5, relB x x = true
  decide

theorem witnessFrame_trans :
    ∀ x y z, witnessFrame.rel x y → witnessFrame.rel y z → witnessFrame.rel x z := by
  show ∀ x y z : Fin 5, relB x y = true → relB y z = true → relB x z = true
  decide

theorem witnessFrame_conn :
    ∀ x y z, witnessFrame.rel x y → witnessFrame.rel x z →
      witnessFrame.rel y z ∨ witnessFrame.rel z y := by
  show ∀ x y z : Fin 5, relB x y = true → relB x z = true → relB y z = true ∨ relB z y = true
  decide

/-! ## § 4. The shared-vocabulary bisimulation -/

/-- Boolean bisimulation relation:
`{(0,0),(1,0),(2,2),(2,4),(3,1),(3,3),(4,2),(4,4)}`. -/
def ZB : Fin 5 → Fin 5 → Bool
  | 0, 0 => true
  | 1, 0 => true
  | 2, 2 => true
  | 2, 4 => true
  | 3, 1 => true
  | 3, 3 => true
  | 4, 2 => true
  | 4, 4 => true
  | _, _ => false

/-- The bisimulation relation between the two models. -/
@[reducible] def Z : witnessFrame.states → witnessFrame.states → Prop := fun a b => ZB a b = true

theorem Z_links_points : Z w₁ w₂ := by decide

/-- Atomic harmony on the shared vocabulary, stated over `Fin 5`. -/
theorem Z_atoms_aux :
    ∀ (a b : Fin 5), ZB a b = true → ∀ n ∈ Vshared, (v1 n a = true ↔ v2 n b = true) := by
  decide

/-- Forth condition, stated over `Fin 5`. -/
theorem Z_zig_aux :
    ∀ (a b : Fin 5), ZB a b = true → ∀ a', relB a a' = true →
      ∃ b', relB b b' = true ∧ ZB a' b' = true := by
  decide

/-- Back condition, stated over `Fin 5`. -/
theorem Z_zag_aux :
    ∀ (a b : Fin 5), ZB a b = true → ∀ b', relB b b' = true →
      ∃ a', relB a a' = true ∧ ZB a' b' = true := by
  decide

/-- `Z` is a `{p1,p2}`-bisimulation between `M₁` and `M₂`. -/
theorem Z_bisim : VBisimulation witnessFrame witnessFrame val₁ val₂ Vshared Z :=
  ⟨Z_atoms_aux, Z_zig_aux, Z_zag_aux⟩

/-! ## § 5. The witness behaves as required -/

theorem M1_forces_phi : forces witnessFrame val₁ w₁ φ := by
  have h : bForces 5 relB v1 (0 : Fin 5) φ = true := by decide
  exact (bForces_iff_forces 5 relB v1 0 φ).mp h

theorem M2_refutes_psi : ¬ forces witnessFrame val₂ w₂ ψ := by
  have h : bForces 5 relB v2 (0 : Fin 5) ψ = false := by decide
  intro hf
  have h2 := (bForces_iff_forces 5 relB v2 0 ψ).mpr hf
  rw [h] at h2
  exact Bool.false_ne_true h2

/-- Shared vocabulary is exactly `{p1, p2} = {0, 1}`. -/
theorem shared_vocab : vars φ ∩ vars ψ = Vshared := by decide

/-! ## § 6. Validity of the implication (Maksimova 1982, Lemma 1) -/

theorem phi_implies_psi : S43Axioms ⊢K (φ ⊃ ψ) := by
  apply completeness_S43
  -- Reduce to validity in r-t-wc frames; introduce the two boxed antecedents
  -- `hA`, `hB`, and (since `forces w (p1 ⋎ p2) = ((forces w p1 → False) → forces w p2)`)
  -- the hypothesis `hnp1 : forces w p1 → False`.
  intro F v hrefl htrans hconn w hA hB hnp1
  by_contra hnp2
  -- `w` does not force `p1 ⋎ p2`.
  have hnor : forces F v w (p1 ⋎ p2) → False := fun h => hnp2 (h hnp1)
  -- Conjuncts of `C_A` and `C_B` at `w` (using reflexivity).
  obtain ⟨_cA1, cA2, cA3⟩ := hA w (hrefl w)
  obtain ⟨_cB1, cB2, cB3⟩ := hB w (hrefl w)
  -- Step 1: `w ⊭ □q1` and `w ⊭ □q2`.
  have hnbq1 : ¬ forces F v w (□ q1) := fun hbq1 => hnor (cA3 hbq1)
  have hnbq2 : ¬ forces F v w (□ q2) := fun hbq2 => hnor (cB3 hbq2)
  -- Step 2: extract refuting successors `y` (for `q1`) and `z` (for `q2`).
  have hne1 : ¬ ∀ u, F.rel w u → forces F v u p2 → forces F v u (□ q1) :=
    fun h => hnbq1 (cA2 h)
  push_neg at hne1
  obtain ⟨y, hwy, hyp2, hynbq1⟩ := hne1
  have hne2 : ¬ ∀ u, F.rel w u → forces F v u p1 → forces F v u (□ q2) :=
    fun h => hnbq2 (cB2 h)
  push_neg at hne2
  obtain ⟨z, hwz, hzp1, hznbq2⟩ := hne2
  -- Step 3: upgrade `y` and `z`.
  obtain ⟨cBy1, _, _⟩ := hB y hwy
  have hyq2 : forces F v y (□ q2) := cBy1 hyp2
  obtain ⟨cAz1, _, _⟩ := hA z hwz
  have hzq1 : forces F v z (□ q1) := cAz1 hzp1
  -- Step 4: weak connectedness gives a contradiction either way.
  rcases hconn w y z hwy hwz with hyz | hzy
  · apply hznbq2
    intro t hzt
    exact hyq2 t (htrans y z t hyz hzt)
  · apply hynbq1
    intro t hyt
    exact hzq1 t (htrans z y t hzy hyt)

/-! ## § 7. Soundness bridge -/

theorem s43_sound_at {χ : Form} (h : S43Axioms ⊢K χ) :
    ∀ (v : ℕ → witnessFrame.states → Prop) (x : witnessFrame.states),
      forces witnessFrame v x χ := by
  intros v x
  have h_forcs := Modal.soundness S43Axioms χ h witnessFrame v
  apply h_forcs
  convert S43Axioms_valid_in_rtc_frame witnessFrame v
    witnessFrame_refl witnessFrame_trans witnessFrame_conn using 1
  tauto

/-! ## § 8. Main theorem: no interpolant exists -/

/-- For the chosen witness, no shared-vocabulary interpolant exists. -/
theorem no_interpolant :
    ¬ ∃ θ : Form,
        (S43Axioms ⊢K (φ ⊃ θ)) ∧
        (S43Axioms ⊢K (θ ⊃ ψ)) ∧
        vars θ ⊆ vars φ ∩ vars ψ := by
  rintro ⟨θ, hφθ, hθψ, hvars⟩
  rw [shared_vocab] at hvars
  -- From ⊢ φ ⊃ θ and M₁,w₁ ⊨ φ:  M₁,w₁ ⊨ θ
  have hθ1 : forces witnessFrame val₁ w₁ θ := s43_sound_at hφθ val₁ w₁ M1_forces_phi
  have hbis := Z_bisim
  have hw : Z w₁ w₂ := Z_links_points
  -- Push θ into the product model (uses only zig + vars θ ⊆ Vshared)
  have hleft := product_preserves_left_zig (v₁ := val₁) (v₂ := val₂) (S := Vshared)
    hbis.zig θ hvars w₁ w₂ hw
  have hprod := hleft.mpr hθ1
  -- Pull θ out to M₂ (uses atoms + zag, and θ's vars all lie in Vshared)
  have hright := product_preserves_right_V (S := Vshared) (V := Vshared)
    hbis.atoms hbis.zag θ (fun n _ hn => hn) w₁ w₂ hw
  have hθ2 : forces witnessFrame val₂ w₂ θ := hright.mp hprod
  -- From ⊢ θ ⊃ ψ:  M₂,w₂ ⊨ ψ — contradiction
  have hψ2 : forces witnessFrame val₂ w₂ ψ := s43_sound_at hθψ val₂ w₂ hθ2
  exact M2_refutes_psi hψ2

/-- **S4.3 lacks Craig interpolation.** Assembled from validity (A) and
non-existence of an interpolant (C). -/
theorem s43_no_interpolation :
    ∃ φ' ψ' : Form,
      (S43Axioms ⊢K (φ' ⊃ ψ')) ∧
      ¬ ∃ θ : Form,
          (S43Axioms ⊢K (φ' ⊃ θ)) ∧
          (S43Axioms ⊢K (θ ⊃ ψ')) ∧
          vars θ ⊆ vars φ' ∩ vars ψ' := by
  exact ⟨φ, ψ, phi_implies_psi, no_interpolant⟩

end S43NoInterpolation

#print axioms S43NoInterpolation.s43_no_interpolation
