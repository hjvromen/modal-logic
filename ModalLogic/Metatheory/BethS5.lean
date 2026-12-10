/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen

# Beth definability for S5

The S5 counterpart of `beth_definability` (for K, in `Interpolation.lean`), obtained
from Craig interpolation for S5 (`craig_interpolation_S5`) by the same argument:

1. Choose a fresh variable `q` and let `φ'` be `φ` with `p` renamed to `q`.
2. Implicit definability over equivalence frames gives `⊢_S5 (φ ∧ p) → (φ' → q)`
   (by `completeness_S5`).
3. Interpolate: `⊢_S5 (φ ∧ p) → θ` and `⊢_S5 θ → (φ' → q)` with `θ` free of `p` and `q`.
4. Rename `q` back to `p` in the second implication. Unlike K, where the axiom set is
   empty, this needs S5's axiom set to be closed under renaming variables
   (`S5Axioms_subst_closed`, `uniform_subst_var_closed`).
5. Combine the two implications into `⊢_S5 φ → (p ↔ θ)`.
-/

import ModalLogic.Metatheory.InterpolationS5

open Classical
open Modal
open BasicModal
open BasicModal.ProofK

noncomputable section

/--
**Implicit definability over S5 frames**: any two valuations on an equivalence frame
that agree on every variable other than `p` and both make `φ` true at `w` agree on `p`
at `w`.
-/
def ImplicitlyDefinedS5 (φ : Form) (p : ℕ) : Prop :=
  ∀ (F : Frame.{0}) (v₁ v₂ : ℕ → F.states → Prop) (w : F.states),
    (∀ x, F.rel x x) →
    (∀ x y, F.rel x y → F.rel y x) →
    (∀ x y z, F.rel x y → F.rel y z → F.rel x z) →
    (∀ n, n ≠ p → ∀ u : F.states, v₁ n u ↔ v₂ n u) →
    forces F v₁ w φ → forces F v₂ w φ →
    (v₁ p w ↔ v₂ p w)

/--
**Explicit definability in S5**: some formula `θ` without `p` satisfies
`⊢_S5 φ → (p ↔ θ)`.
-/
def ExplicitlyDefinedS5 (φ : Form) (p : ℕ) : Prop :=
  ∃ θ : Form, p ∉ vars θ ∧ S5Axioms ⊢K (φ ⊃ (Form.var p ⇔ θ))

/-- S5's axiom set is closed under renaming a variable. -/
lemma S5Axioms_subst_closed (n m : ℕ) :
    ∀ χ ∈ S5Axioms, subst χ n (Form.var m) ∈ S5Axioms := by
  intro χ hχ
  rcases (Set.mem_union _ _ _).mp hχ with ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩
  · exact Set.mem_union_left _ ⟨subst ψ n (Form.var m), rfl⟩
  · exact Set.mem_union_right _ ⟨subst ψ n (Form.var m), rfl⟩

/-- Uniform substitution of a variable for a variable, for any axiom set closed under it. -/
lemma uniform_subst_var_closed {AX : Ctx} {ψ : Form} (n m : ℕ)
    (hAX : ∀ χ ∈ AX, subst χ n (Form.var m) ∈ AX) (h : AX ⊢K ψ) :
    AX ⊢K subst ψ n (Form.var m) := by
  induction h with
  | hyp hmem => exact ProofK.hyp (hAX _ hmem)
  | pl1 => exact ProofK.pl1
  | pl2 => exact ProofK.pl2
  | pl3 => exact ProofK.pl3
  | pl4 => exact ProofK.pl4
  | pl5 => exact ProofK.pl5
  | pl6 => exact ProofK.pl6
  | kdist => exact ProofK.kdist
  | mp _ _ ih1 ih2 => exact ProofK.mp ih1 ih2
  | nec _ ih => exact ProofK.nec ih

/--
**Beth definability theorem for S5**: implicit definability over equivalence frames
implies explicit definability in S5.
-/
theorem beth_definability_S5 (φ : Form) (p : ℕ) :
    ImplicitlyDefinedS5 φ p → ExplicitlyDefinedS5 φ p := by
  intro h_implicit
  obtain ⟨q, hq⟩ : ∃ q, q ∉ vars φ ∧ q ≠ p := exists_fresh (vars φ) p
  -- Step 2: the implication (φ ∧ p) → (φ' → q) is S5-valid, hence S5-provable.
  have h_step4 : S5Axioms ⊢K ((φ & Form.var p) ⊃ (subst φ p (Form.var q) ⊃ Form.var q)) := by
    apply completeness_S5
    intro F v hr hs ht w hφp hφq
    have := h_implicit F v (fun n => if n = p then v q else v n) w hr hs ht
    clear hr hs ht
    simp_all [forces_subst_var]
  -- Step 3: interpolate in S5.
  obtain ⟨θ, hθ1, hθ2, hθ3⟩ : ∃ θ : Form, (S5Axioms ⊢K ((φ & Form.var p) ⊃ θ)) ∧
      (S5Axioms ⊢K (θ ⊃ (subst φ p (Form.var q) ⊃ Form.var q))) ∧
      vars θ ⊆ vars (φ & Form.var p) ∩ vars (subst φ p (Form.var q) ⊃ Form.var q) :=
    craig_interpolation_S5 _ _ h_step4
  have hθ4 : p ∉ vars θ := by
    intro hp; specialize hθ3 hp; simp_all [ vars ] ;
    have h_vars_subst : vars (subst φ p (Form.var q)) ⊆ (vars φ \ {p}) ∪ {q} := by
      exact vars_subst_var φ p q;
    have := h_vars_subst hθ3
    simp [Finset.mem_sdiff, Finset.mem_singleton] at this
    exact hq.2 this.symm
  have hθ5 : q ∉ vars θ := by
    intro hqθ; have := hθ3 hqθ; simp_all [ vars ] ;
  -- Step 5, first half: φ → (p → θ).
  have hθ6 : S5Axioms ⊢K (φ ⊃ (Form.var p ⊃ θ)) :=
    imp_switch (and_right_imp.mp hθ1)
  -- Step 4 and step 5, second half: rename q back to p, giving φ → (θ → p).
  have hθ7 : S5Axioms ⊢K (φ ⊃ (θ ⊃ Form.var p)) := by
    have h7 : S5Axioms ⊢K (subst θ q (Form.var p) ⊃
        (subst (subst φ p (Form.var q)) q (Form.var p) ⊃ subst (Form.var q) q (Form.var p))) :=
      uniform_subst_var_closed q p (S5Axioms_subst_closed q p) hθ2
    have h8 : subst θ q (Form.var p) = θ := subst_not_in_vars θ q (Form.var p) hθ5
    have h9 : subst (subst φ p (Form.var q)) q (Form.var p) = φ :=
      subst_var_roundtrip φ p q hq.1 hq.2.symm
    have h10 : subst (Form.var q) q (Form.var p) = Form.var p := if_pos rfl
    rw [h8, h9, h10] at h7
    exact imp_switch h7
  exact ⟨θ, hθ4, combine_impl_to_iff hθ6 hθ7⟩

end
