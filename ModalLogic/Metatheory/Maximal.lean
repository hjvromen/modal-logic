import ModalLogic.Metatheory.MaximalLindenbaum

/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

/-!
# Maximal Consistent Sets — Derived Properties

This file builds on the definitions in `MaximalDefs` and the Lindenbaum extension
theorem in `MaximalLindenbaum` to derive the working API for maximal consistent sets.

The overall development of maximal consistent sets is split across three files:

1. **`MaximalDefs`** — Semantic consistency, finite conjunctions, axiomatic consistency
   definitions (`sem_cons`, `fin_conj`, `ax_consist`, `max_ax_consist`)
2. **`MaximalLindenbaum`** — Key technical lemmas (`five`, `six`) and Lindenbaum's lemma
3. **`Maximal`** *(this file)* — Derived properties and the working API for maximal sets

## Main Results

* `exercise1` — If a finite subset L ⊆ Γ proves φ and Γ is maximal, then φ ∈ Γ
* `max_dn` — Double negation holds in maximal sets
* `max_notiff` — φ ∉ Γ ↔ ¬φ ∈ Γ in maximal sets
* `max_imp_1` — Implication introduction in maximal sets
* `max_imp_2` — Modus ponens in maximal sets
* `max_conj_1/2/3` — Conjunction introduction and elimination in maximal sets
* `max_boxdn` — Box respects double negation in maximal sets
* `max_equiv` — Alternative characterization of maximal consistency
-/

open Classical
--open Modal
open Modal
open BasicModal
open BasicModal.ProofK

noncomputable section

------------------------------------------------------------------------------
-- § 6. Maximal Consistent Sets - Derived Properties
------------------------------------------------------------------------------

/-- **Helper for Exercise 1**: Technical lemma for combining derivations. -/
lemma ex1help {AX Γ : Ctx} {φ : Form} {L L' : List Form} :
  (∀ ψ ∈ L, ψ ∈ Γ) →
  ProofK AX (fin_conj L ⊃ φ) →
  (∀ ψ ∈ L', ψ ∈ Set.insert φ Γ) →
  ∃ L'' : List Form, (∀ ψ ∈ L'', ψ ∈ Γ) ∧ ProofK AX (fin_conj L'' ⊃ fin_conj L') := by
  intro hL hL_impφ hL'
  induction L' with
  | nil =>
    refine ⟨[], ?_, ?_⟩
    · intro ψ hmem; cases hmem  -- impossible: no elements in empty list
    · exact identity
  | cons hd tl ih =>
    have h_hd : hd ∈ Set.insert φ Γ := hL' hd (by simp)
    have h_tl : ∀ ψ ∈ tl, ψ ∈ Set.insert φ Γ := by
      intro ψ hmem
      exact hL' ψ (by simp [hmem])
    obtain ⟨L'', hL''_subΓ, h_imp_tail⟩ := ih h_tl
    rcases (Set.mem_insert_iff.mp h_hd) with h_eqφ | h_hd_inΓ
    · -- Case: hd = φ, use L ++ L''
      subst h_eqφ
      refine ⟨(L'' ++ L), ?_, ?_⟩
      · intro ψ hmem
        have : (ψ ∈ L'') ∨ (ψ ∈ L) := (List.mem_append).1 hmem
        cases this with
        | inl hψL'' => exact hL''_subΓ ψ hψL''
        | inr hψL   => exact hL ψ hψL
      · exact (cut (mp pl6 fin_conj_append)
              (cut (mp pl5 and_switch)
                  (imp_and_and_imp (mp (mp pl4 hL_impφ) h_imp_tail))))
    · -- Case: hd ∈ Γ, use hd :: L''
      refine ⟨(hd :: L''), ?_, ?_⟩
      · intro ψ hmem
        have : (ψ = hd) ∨ (ψ ∈ L'') := by
          simpa [List.mem_cons] using hmem
        cases this with
        | inl h_eq  => subst h_eq; exact h_hd_inΓ
        | inr hψL'' => exact hL''_subΓ ψ hψL''
      · exact imp_and_imp h_imp_tail

/--
**Exercise 1 (General Deduction)**: If a finite subset L ⊆ Γ proves φ
and Γ is maximally consistent, then φ ∈ Γ.

This is the key bridge between syntactic derivability and semantic membership.
-/
lemma exercise1 {AX Γ : Ctx} {φ : Form} {L : List Form} :
  max_ax_consist AX Γ → (∀ ψ ∈ L, ψ ∈ Γ) → ProofK AX (fin_conj L ⊃ φ) → φ ∈ Γ := by
  intro h1 h2 h3
  by_contra h4
  obtain ⟨h1, h5⟩ := h1
  -- Γ ∪ {φ} is inconsistent by maximality
  specialize h5 (Γ ∪ {φ})
  simp at h5
  specialize h5 (Set.ssubset_insert h4)
  rw [ax_consist] at h5
  push_neg at h5
  -- So there exists L' ⊆ Γ proving ⊥
  obtain ⟨L', h5⟩ := h5
  obtain ⟨h5, h6⟩ := h5
  rw [fin_ax_consist] at h6
  push_neg at h6
  -- Use ex1help to combine the derivations
  have h7 := ex1help h2 h3 h5
  obtain ⟨L'', h7⟩ := h7
  obtain ⟨h7, h8⟩ := h7
  -- L'' ⊆ Γ proves ⊥, contradicting consistency
  apply h1 L'' h7
  exact cut h8 h6

/--
**Common pattern extractor**: Derive a single formula from a single premise
in a maximally consistent set.
-/
private lemma max_derive_single {AX Γ : Ctx} {φ ψ : Form}
  (hmax : max_ax_consist AX Γ) (hφ : φ ∈ Γ) (himp : ProofK AX (φ ⊃ ψ)) : ψ ∈ Γ := by
  apply exercise1 hmax (L := [φ])
  · intro χ hmem
    rw [List.mem_singleton] at hmem
    rw [hmem]
    exact hφ
  · simp only [fin_conj]
    exact cut (mp pl5 phi_and_true) himp

-- Properties of maximally consistent sets

/-- **Double negation** holds in maximally consistent sets. -/
lemma max_dn (AX Γ : Ctx) (h : max_ax_consist AX Γ) (φ : Form) :
  (φ ∈ Γ) ↔ (∼∼φ) ∈ Γ := by
  constructor
  · intro h1
    have h2 : (∀ ψ ∈ [φ], ψ ∈ Γ) → ProofK AX (fin_conj [φ] ⊃ (∼∼φ)) → (∼∼φ) ∈ Γ :=
      exercise1 h
    apply h2
    · intro ψ hψ; simp at hψ; subst hψ; exact h1
    · exact (cut (mp pl5 phi_and_true) dni)
  · intro h1
    have h2 : (∀ ψ ∈ [∼∼φ], ψ ∈ Γ) → ProofK AX (fin_conj [∼∼φ] ⊃ φ) → φ ∈ Γ :=
      exercise1 h
    apply h2
    · intro ψ hψ; simp at hψ; subst hψ; exact h1
    · exact (cut (mp pl5 phi_and_true) dne)

/-- **Box respects double negation**: ¬□φ → ¬□¬¬φ in maximally consistent sets. -/
lemma max_boxdn (AX Γ : Ctx) (h : max_ax_consist AX Γ) (φ : Form) :
  (∼(□φ)) ∈ Γ → (∼(□(∼(∼φ)))) ∈ Γ := by
  intro h1
  have h2 : (∀ ψ ∈ [(∼(□φ))], ψ ∈ Γ) → ProofK AX (fin_conj [(∼(□φ))] ⊃ (∼(□(∼(∼φ))))) →
    (∼(□(∼(∼φ)))) ∈ Γ := exercise1 h
  apply h2
  · intro ψ hψ; simp at hψ; subst hψ; exact h1
  · exact (cut (mp pl5 phi_and_true) (mp pl5 box_dn))

/-- **Negation characterization**: φ ∉ Γ ↔ ¬φ ∈ Γ in maximally consistent sets. -/
lemma max_notiff (AX Γ : Ctx) (h : max_ax_consist AX Γ) (φ : Form) :
  (φ ∉ Γ) ↔ (∼φ) ∈ Γ := by
  have hcons : ax_consist AX Γ := max_imp_ax h
  have hdec_noboth :
      ∀ ψ, ((ψ ∈ Γ) ∨ (∼ψ) ∈ Γ) ∧ ¬(ψ ∈ Γ ∧ (∼ψ) ∈ Γ) :=
    (six AX Γ hcons).mp h
  constructor
  · -- φ ∉ Γ → ¬φ ∈ Γ
    intro hnot
    have hφ := hdec_noboth φ
    cases hφ.1 with
    | inl hφin  => exact (hnot hφin).elim
    | inr hneg  => exact hneg
  · -- ¬φ ∈ Γ → φ ∉ Γ
    intro hneg
    have hφ := hdec_noboth φ
    intro hφin
    exact (hφ.2 ⟨hφin, hneg⟩)

/-- **Implication introduction**: (φ ∈ Γ → ψ ∈ Γ) implies (φ ⊃ ψ) ∈ Γ. -/
lemma max_imp_1 {AX Γ : Ctx} {φ ψ : Form} :
  max_ax_consist AX Γ → (φ ∈ Γ → ψ ∈ Γ) → (φ ⊃ ψ) ∈ Γ := by
  intro h1 h2
  rw [imp_iff_not_or] at h2
  cases h2 with
  | inl h2 =>
    -- ¬φ ∈ Γ, so prove (φ ⊃ ψ) from ¬φ
    have h3 : (∀ χ ∈ [∼φ], χ ∈ Γ) → ProofK AX (fin_conj [∼φ] ⊃ (φ ⊃ ψ)) → (φ ⊃ ψ) ∈ Γ :=
      exercise1 h1
    apply h3
    · intro χ hχ; simp at hχ; subst hχ; exact (max_notiff AX Γ h1 φ).mp h2
    · exact cut (mp pl5 phi_and_true) (and_right_imp.mp exfalso)
  | inr h2 =>
    -- ψ ∈ Γ, so prove (φ ⊃ ψ) from ψ
    have h3 : (∀ χ ∈ [ψ], χ ∈ Γ) → ProofK AX (fin_conj [ψ] ⊃ (φ ⊃ ψ)) → (φ ⊃ ψ) ∈ Γ :=
      exercise1 h1
    apply h3
    · intro χ hχ; simp at hχ; subst hχ; exact h2
    · exact (cut (mp pl5 phi_and_true) pl1)

/-- **Modus ponens**: If (φ ⊃ ψ) ∈ Γ and φ ∈ Γ, then ψ ∈ Γ. -/
lemma max_imp_2 {AX Γ : Ctx} {φ ψ : Form} :
  max_ax_consist AX Γ → (φ ⊃ ψ) ∈ Γ → φ ∈ Γ → ψ ∈ Γ := by
  intro h1 h2 h3
  have h4 : (∀ χ ∈ [φ, (φ ⊃ ψ)], χ ∈ Γ) → ProofK AX (fin_conj [φ, (φ ⊃ ψ)] ⊃ ψ) → ψ ∈ Γ :=
    exercise1 h1
  apply h4
  · intro χ h5
    cases h5 with
    | head => exact h3
    | tail _ h5 =>
      cases h5 with
      | head => exact h2
      | tail _ h5 => cases h5
  · exact and_right_imp.mpr (mp pl5 phi_and_true)

/-- **Conjunction introduction**: φ ∈ Γ ∧ ψ ∈ Γ implies (φ ∧ ψ) ∈ Γ. -/
lemma max_conj_1 {AX Γ : Ctx} {φ ψ : Form} :
  max_ax_consist AX Γ → (φ ∈ Γ ∧ ψ ∈ Γ) → (φ & ψ) ∈ Γ := by
  intro h1 h2
  have h3 : (∀ χ ∈ [φ], χ ∈ Γ) → ProofK AX (fin_conj [φ] ⊃ (ψ ⊃ (φ & ψ))) →
    (ψ ⊃ (φ & ψ)) ∈ Γ := exercise1 h1
  apply max_imp_2 h1
  · apply h3
    · intro χ hχ; simp at hχ; subst hχ; exact h2.left
    · exact (cut (mp pl5 phi_and_true) pl4)
  · exact h2.right

/-- **Left conjunction elimination**: (φ ∧ ψ) ∈ Γ implies φ ∈ Γ. -/
lemma max_conj_2 {AX Γ : Ctx} {φ ψ : Form} :
  max_ax_consist AX Γ → (φ & ψ) ∈ Γ → φ ∈ Γ := by
  intro h1 h2
  have h3 : (∀ χ ∈ [(φ & ψ)], χ ∈ Γ) → ProofK AX (fin_conj [(φ & ψ)] ⊃ φ) → φ ∈ Γ :=
    exercise1 h1
  apply h3
  · intro χ hχ; simp at hχ; subst hχ; exact h2
  · exact (cut (mp pl5 phi_and_true) pl5)

/-- **Right conjunction elimination**: (φ ∧ ψ) ∈ Γ implies ψ ∈ Γ. -/
lemma max_conj_3 {AX Γ : Ctx} {φ ψ : Form} :
  max_ax_consist AX Γ → (φ & ψ) ∈ Γ → ψ ∈ Γ := by
  intro h1 h2
  have h3 : (∀ χ ∈ [(φ & ψ)], χ ∈ Γ) → ProofK AX (fin_conj [(φ & ψ)] ⊃ ψ) → ψ ∈ Γ :=
    exercise1 h1
  apply h3
  · intro χ hχ; simp at hχ; subst hχ; exact h2
  · exact (cut (mp pl5 phi_and_true) pl6)

/--
**Alternative characterization**: Maximal consistency via subset maximality.
Γ is maximal iff it's consistent and equals any consistent extension.
-/
lemma max_equiv (AX Γ : Ctx) : max_ax_consist AX Γ ↔ ax_consist AX Γ ∧
  ∀ Γ', ax_consist AX Γ' → Γ ⊆ Γ' → Γ = Γ' := by
  constructor
  · intro h1
    constructor
    · exact h1.left
    · intro Γ' h2 h3
      rw [Set.Subset.antisymm_iff]
      constructor
      · exact h3
      · by_contra h4
        exact h1.right Γ' ⟨h3, h4⟩ h2
  · intro h1
    constructor
    · exact h1.left
    · intro Γ' h2
      by_contra h3
      rw [Set.ssubset_def] at h2
      apply h2.right
      rw [h1.right Γ' h3 h2.left]

end
