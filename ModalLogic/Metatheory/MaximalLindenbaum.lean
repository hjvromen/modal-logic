import ModalLogic.Metatheory.MaximalDefs

/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

/-!
# Key Technical Lemmas and Lindenbaum's Lemma

This file contains the technical lemmas needed for the Lindenbaum extension theorem,
and the theorem itself. Together with `MaximalDefs`, these provide the full
infrastructure for constructing canonical models.

## Main Results

* `five` — If Γ ∪ {φ} is inconsistent, then some finite subset of Γ proves ¬φ
* `six` — Characterization of maximal consistency: Γ is maximal iff it decides every formula
* `lindenbaum` — Every consistent set extends to a maximally consistent set (Zorn's lemma)
* `max_ax_exists` — Every semantically consistent axiom system has a maximally consistent set

## References

- Blackburn, de Rijke, Venema: "Modal Logic" (2001), Chapter 4
- Hughes & Cresswell: "A New Introduction to Modal Logic" (1996)
- Chellas: "Modal Logic: An Introduction" (1980)
-/

open Classical
--open Modal
open Modal
open BasicModal
open BasicModal.ProofK

noncomputable section

------------------------------------------------------------------------------
-- § 4. Key Technical Lemmas
------------------------------------------------------------------------------

/--
**Lemma 5 (Helper)**: Technical decomposition lemma for separating φ from context Γ.

If every formula in L is either in Γ or equals φ, and L proves b,
then we can extract a subset L' ⊆ Γ that proves φ ⊃ b.

This is used to show: if Γ ∪ {φ} is inconsistent, then Γ proves ¬φ.
-/
lemma five_helper (AX : Ctx) :
  ∀ Γ : Ctx, ∀ φ : Form, ∀ L : List Form, ∀ b : Form,
  (∀ ψ ∈ L, (ψ ∈ Γ) ∨ (ψ = φ)) → ProofK AX (fin_conj L ⊃ b) → ∃ L',
  (∀ ψ ∈ L', ψ ∈ Γ) ∧ ProofK AX (fin_conj L' ⊃ (φ ⊃ b)) := by
  intro Γ φ L b h1 h2
  revert b
  induction L with
  | nil =>
    -- Base case: empty list
    intro b h2
    use ([] : List Form)
    constructor
    · intro ψ h3
      cases h3  -- impossible: no elements in empty list
    · exact imp_if_imp_imp h2
  | cons hd tl ih =>
    intro b h2
    have h1a : ∀ (ψ : Form), ψ ∈ tl → (ψ ∈ Γ) ∨ (ψ = φ) := by
      intro ψ h2
      apply h1 ψ (List.mem_cons_of_mem hd h2)
    have h1b : (hd ∈ Γ) ∨ (hd = φ) := by
      apply h1 hd
      left
    cases h1b with
    | inl h1b => -- hd ∈ Γ: keep it in the result
      have h3 := and_right_imp.mp h2
      obtain ⟨L', ih⟩ := ih h1a (hd ⊃ b) h3
      use (hd::L' : List Form)
      obtain ⟨ih_left, ih_right⟩ := ih
      constructor
      · intro ψ h4
        cases h4 with
        | head => exact h1b
        | tail _ h4 => apply ih_left ψ h4
      · rw [imp_shift] at ih_right
        rw [← imp_conj_imp_imp] at ih_right
        exact ih_right
    | inr h1b => -- hd = φ: use it to strengthen the conclusion
      have h5 : ProofK AX (fin_conj tl ⊃ (φ ⊃ b)) := h1b ▸ (and_right_imp.mp h2)
      obtain ⟨L', ih⟩ := ih h1a (φ ⊃ b) h5
      use (L' : List Form)
      constructor
      · exact ih.left
      · exact imp_imp_iff_imp.mp ih.right

/--
**Lemma 5 (Deduction Principle)**: If Γ ∪ {φ} is inconsistent,
then some finite subset of Γ proves ¬φ.

This is essentially a semantic deduction theorem for consistency.
-/
lemma five (AX : Ctx) :
  ∀ Γ : Ctx, ∀ φ : Form, ¬ ax_consist AX (Γ ∪ {φ}) → ∃ L',
  (∀ ψ ∈ L', ψ ∈ Γ) ∧ ProofK AX (fin_conj L' ⊃ (∼φ)) := by
  intro Γ φ h1
  rw [ax_consist] at h1
  push_neg at h1
  obtain ⟨L, h1⟩ := h1
  have h2 := five_helper AX Γ φ L Form.bot
  obtain ⟨h1_left, h1_right⟩ := h1
  have h3 : (∀ (ψ : Form), ψ ∈ L → (ψ ∈ Γ) ∨ ψ = φ) := by
    intro ψ this
    have hmem : ψ ∈ Γ ∪ {φ} := h1_left ψ this
    rw [Set.mem_union, Set.mem_singleton_iff] at hmem
    exact hmem
  apply h2 h3
  rw [fin_ax_consist] at h1_right
  push_neg at h1_right
  exact h1_right

/--
**Lemma 6 (Helper)**: In a maximally consistent set, the law of excluded middle holds:
for every φ, either φ ∈ Γ or ¬φ ∈ Γ.
-/
lemma six_helper (AX Γ : Ctx) :
  max_ax_consist AX Γ → ∀ φ : Form, (φ ∈ Γ) ∨ (∼φ) ∈ Γ := by
  intro h1 φ
  rw [or_iff_not_and_not]
  by_contra h2
  obtain ⟨h2l, h2r⟩ := h2
  obtain ⟨h1l, h1r⟩ := h1
  have h2 := h1r (Γ ∪ {φ})
  have h3 := h1r (Γ ∪ {∼φ})
  -- Both Γ ∪ {φ} and Γ ∪ {¬φ} are inconsistent by maximality
  have h4 : ¬ ax_consist AX (Γ ∪ {∼φ}) := by
    apply h3
    simpa [Set.union_singleton] using Set.ssubset_insert h2r
  have h5 : ¬ ax_consist AX (Γ ∪ {φ}) := by
    apply h2
    simpa [Set.union_singleton] using Set.ssubset_insert h2l
  clear h2 h3
  -- Apply Lemma 5 to both branches
  obtain ⟨L', h6⟩ := five AX Γ φ h5
  obtain ⟨L, h7⟩ := five AX Γ (∼φ) h4
  obtain ⟨h6l, h6r⟩ := h6
  obtain ⟨h7l, h7r⟩ := h7
  -- Combine to get contradiction: L' proves ¬φ and L proves φ
  -- First combine into a conjunction: (¬φ ∧ ¬¬φ)
  have h8 := imp_and_and_imp (mp (mp pl4 h6r) h7r)
  -- (¬φ ∧ ¬¬φ) is equivalent to (¬φ ∧ φ) by double negation
  -- And (¬φ ∧ φ) ↔ ⊥ (after swapping to (φ ∧ ¬φ))
  have h12 := cut (mp pl6 fin_conj_append) (cut h8 (mp pl5 contra_equiv_false))
  have h13 : (∀ (ψ : Form), ψ ∈ L' ++ L → ψ ∈ Γ) := by
    intro ψ h13
    rw [List.mem_append] at h13
    cases h13 with
    | inl h13 => exact (h6l ψ) h13
    | inr h13 => exact (h7l ψ) h13
  exact absurd h12 ((h1l (L' ++ L)) h13)

/--
**Lemma 6 (Characterization of Maximal Consistency)**:
Γ is maximally AX-consistent if and only if for every formula φ,
exactly one of {φ, ¬φ} is in Γ.

This gives a semantic characterization: maximal consistent sets are "complete theories"
that decide every formula.
-/
lemma six (AX Γ : Ctx) (h : ax_consist AX Γ) :
  max_ax_consist AX Γ ↔ ∀ φ, ((φ ∈ Γ) ∨ (∼φ) ∈ Γ) ∧ ¬(φ ∈ Γ ∧ (∼φ) ∈ Γ) := by
  constructor
  · -- (→) Maximal ⇒ decides every formula
    intro h1 φ
    constructor
    · -- Excluded middle: φ ∨ ¬φ ∈ Γ
      exact six_helper (AX:=AX) (Γ:=Γ) h1 φ
    · -- Not both: ¬(φ ∈ Γ ∧ ¬φ ∈ Γ)
      intro hboth
      rcases hboth with ⟨hφ, hnotφ⟩
      have all_in : ∀ ψ ∈ ([φ, ∼φ] : List Form), ψ ∈ Γ := by
        intro ψ hψ
        simp at hψ
        rcases hψ with hψ | hψ
        · subst hψ; exact hφ
        · subst hψ; exact hnotφ
      have hfin : fin_ax_consist AX [φ, ∼φ] := h [φ, ∼φ] all_in
      exact hfin (fin_conj_simp φ)
  · -- (←) Decides every formula ⇒ maximal
    intro hdec
    constructor
    · -- Γ is consistent (given as hypothesis h)
      exact h
    · -- Show maximality: any proper superset is inconsistent
      intro Γ' hproper
      rcases hproper with ⟨hsub, hnot_sub⟩
      -- Find witness ψ ∈ Γ' \ Γ
      rcases Set.not_subset.mp hnot_sub with ⟨ψ, hψΓ', hψnotΓ⟩
      -- By decidability, we know either ψ ∈ Γ or ¬ψ ∈ Γ
      have hdisj : (ψ ∈ Γ) ∨ (∼ψ) ∈ Γ := (hdec ψ).1
      -- Since ψ ∉ Γ, we must have ¬ψ ∈ Γ
      have hnotψΓ : (∼ψ) ∈ Γ := by
        cases hdisj with
        | inl hψΓ => exact (hψnotΓ hψΓ).elim
        | inr h => exact h
      -- So Γ' contains both ψ and ¬ψ (since Γ ⊆ Γ')
      have hnotψΓ' : (∼ψ) ∈ Γ' := Set.mem_of_subset_of_mem hsub hnotψΓ
      -- Hence Γ' is inconsistent: it contains both ψ and ¬ψ
      rw [ax_consist]
      push_neg
      refine ⟨([ψ, ∼ψ] : List Form), ?_, ?_⟩
      · -- Show all elements of [ψ, ¬ψ] are in Γ'
        intro χ hχ
        simp at hχ
        rcases hχ with hχ | hχ
        · subst hχ; exact hψΓ'
        · subst hχ; exact hnotψΓ'
      · -- Show [ψ, ¬ψ] is inconsistent
        rw [fin_ax_consist]
        push_neg
        exact fin_conj_simp ψ

------------------------------------------------------------------------------
-- § 5. Lindenbaum's Lemma (Existence of Maximal Extensions)
------------------------------------------------------------------------------

/--
**Chain helper for Lindenbaum**: If every formula in a finite list L appears
somewhere in a chain c, then all formulas appear together in some single element of c.

This uses the chain property: any two elements are comparable, so we can find
a common upper bound containing all formulas.
-/
lemma lindenhelper
  (c : Set Ctx) (h : c.Nonempty) (h1 : IsChain (· ⊆ ·) c) (L : List Form) :
  (∀ φ ∈ L, φ ∈ ⋃₀ c) → ∃ m ∈ c, (∀ ψ ∈ L, ψ ∈ m) := by
  intro h2
  induction L with
  | nil =>
    -- Empty list: pick any element from the chain
    rcases h with ⟨m, hm⟩
    refine ⟨m, hm, ?_⟩
    intro ψ hmem; cases hmem  -- impossible: no elements in empty list
  | cons hd tl ih =>
    -- Get element m containing all of tl (by IH)
    have h2_tl : ∀ φ ∈ tl, φ ∈ ⋃₀ c := by
      intro φ hφ
      exact h2 φ (List.mem_cons_of_mem hd hφ)
    rcases ih h2_tl with ⟨m, hm, htl⟩
    -- Get element m' containing hd
    have h_hd_in_sUnion : hd ∈ ⋃₀ c := h2 hd (by simp)
    -- Unpack the sUnion membership
    rcases h_hd_in_sUnion with ⟨m', hm', hhdm'⟩
    -- By chain property, m and m' are comparable
    have hcomp := h1.total hm hm'
    -- Take the larger one (which is still in the chain)
    have h_union_in_c : m' ∪ m ∈ c := by
      cases hcomp with
      | inl hsub =>
        have : m' ∪ m = m' := Set.union_eq_left.mpr hsub
        simpa [this] using hm'
      | inr hsub =>
        have : m' ∪ m = m := Set.union_eq_right.mpr hsub
        simpa [this] using hm
    refine ⟨m' ∪ m, h_union_in_c, ?_⟩
    intro ψ hmem
    have hcons : (ψ = hd) ∨ (ψ ∈ tl) := by
      simpa [List.mem_cons] using hmem
    have : (ψ ∈ m') ∨ (ψ ∈ m) := by
      cases hcons with
      | inl hEq => subst hEq; exact Or.inl hhdm'
      | inr hψtl => exact Or.inr (htl ψ hψtl)
    simpa [Set.mem_union] using this

/--
**Lindenbaum's Lemma**: Every consistent set Γ can be extended to a maximally
consistent set Γ' ⊇ Γ.

**Proof Strategy**: Apply Zorn's lemma to the poset P of all consistent extensions of Γ,
ordered by inclusion. Show that every chain has an upper bound (its union), then Zorn
gives a maximal element, which is maximally consistent.

This is the key existence theorem that enables the canonical model construction.
-/
lemma lindenbaum (AX Γ : Ctx) (hax : ax_consist AX Γ) :
  ∃ Γ', max_ax_consist AX Γ' ∧ Γ ⊆ Γ' := by
  -- Define the poset: consistent extensions of Γ
  let P := { Γ'' | Γ'' ⊇ Γ ∧ ax_consist AX Γ''}
  -- Show every chain has an upper bound
  have h : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ ub ∈ P, ∀ S ∈ c, S ⊆ ub := by
    intro c h2 h3
    by_cases h4 : c.Nonempty
    · -- Non-empty chain: union is an upper bound
      use ⋃₀ c
      have h5 := lindenhelper c h4 h3
      constructor
      · constructor
        · -- ⋃₀ c ⊇ Γ
          obtain ⟨Γ'', h4⟩ := h4
          have h6 := Set.mem_of_mem_of_subset h4 h2
          obtain ⟨h6, _⟩ := h6
          apply Set.subset_sUnion_of_subset c Γ'' h6 h4
        · -- ⋃₀ c is consistent
          intro L h6
          -- Find single element containing all of L
          obtain ⟨m, h5⟩ := h5 L h6
          obtain ⟨h7, h5⟩ := h5
          obtain ⟨_, h9⟩ := (Set.mem_of_mem_of_subset h7 h2)
          apply h9
          exact h5
      · -- Every s ∈ c is a subset of ⋃₀ c
        intro S h7
        exact Set.subset_sUnion_of_mem h7
    · -- Empty chain: Γ itself is an upper bound
      use Γ
      constructor
      · constructor
        · exact Set.Subset.rfl
        · exact hax
      · intro S hs
        exfalso
        exact h4 ⟨S, hs⟩
  -- Γ is in P
  have : Γ ∈ P := by
    constructor
    · exact Set.Subset.rfl
    · exact hax
  -- Apply Zorn's lemma
  obtain ⟨Γ', hmax⟩ := zorn_subset P h
  use Γ'
  -- hmax : (Γ' ∈ P) ∧ (∀ y ∈ P, Γ' ⊆ y → y ⊆ Γ')
  obtain ⟨h_in_P, h_maximal⟩ := hmax
  constructor
  · -- Show Γ' is maximally consistent
    constructor
    · -- Γ' is consistent
      exact h_in_P.2
    · -- Γ' is maximal: any proper superset is inconsistent
      intro Γ'' hproper
      rcases hproper with ⟨hsub, hnot_sub⟩
      intro hcons
      -- If Γ'' were consistent, Zorn's maximality would force Γ'' ⊆ Γ'
      have h_eq : Γ'' = Γ' := by
        apply Set.Subset.antisymm
        · -- Γ'' ⊆ Γ' by Zorn's maximality
          apply h_maximal
          · -- Γ'' ∈ P: it extends Γ and is consistent
            constructor
            · -- Γ'' ⊇ Γ
              apply Set.Subset.trans h_in_P.1 hsub
            · -- Γ'' is consistent
              exact hcons
          · -- Γ' ⊆ Γ''
            exact hsub
        · -- Γ' ⊆ Γ'' by assumption
          exact hsub
      -- But this contradicts Γ' ⊂ Γ'' (proper subset means not equal)
      exact hnot_sub (h_eq ▸ Set.Subset.rfl)
  · -- Γ ⊆ Γ'
    exact h_in_P.1

/--
**Corollary 8 (Existence Theorem)**: Every semantically consistent axiom system
has at least one maximally consistent set.

**Proof**: The empty set ∅ is consistent (proves nothing), so by Lindenbaum
it extends to a maximal consistent set.

This existence result is crucial for the canonical model: we know there are
"enough" maximally consistent sets to Form a complete model.
-/
lemma max_ax_exists (AX : Ctx) (hax : sem_cons AX) :
  ∃ Γ : Ctx, max_ax_consist AX Γ := by
  -- Show ∅ is consistent
  have h₁ : ax_consist AX ∅ := by
    intro L hL
    -- All elements of L are in ∅, so L = []
    have hL_nil : L = [] := listempty hL (rfl : (∅ : Ctx) = ∅)
    subst hL_nil
    -- ⊤ ⊃ ⊥ is not provable in consistent systems
    by_contra hcontra
    have hImp : ProofK AX (fin_conj ([] : List Form) ⊃ Form.bot) := not_not.mp hcontra
    -- From ⊤ ⊃ ⊥ and ⊤, derive ⊥
    have hBot : ProofK AX Form.bot := mp hImp prtrue
    exact (nprfalse AX hax) hBot
  -- Apply Lindenbaum to ∅
  obtain ⟨Γ, hΓ_cons, _⟩ := lindenbaum AX ∅ h₁
  exact ⟨Γ, hΓ_cons⟩

end
