import ModalLogic.Semantics.Soundness
import ModalLogic.Syntax.SyntaxLemmas
import Mathlib.Order.Zorn

/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen
-/

/-!
# Semantic Consistency, Finite Conjunctions, and Axiomatic Consistency

This file provides the foundational definitions for maximal consistent sets
and Lindenbaum's lemma, used in the canonical model construction for
completeness proofs of normal modal logics.

## Main Definitions

* `sem_cons` — Semantic consistency of an axiom set
* `fin_conj` — Finite conjunction of a list of formulas
* `fin_ax_consist` — Finite axiomatic consistency of a list
* `ax_consist` — Axiomatic consistency of a set of formulas
* `max_ax_consist` — Maximal axiomatic consistency

## Main Results

* `sem_consK`, `sem_consT`, `sem_consS4`, `sem_consS5`, … — Semantic consistency
  of all 16 cube axiom systems, witnessed by the one-element frame
* `nprfalse` — Semantic consistency implies syntactic consistency
* `fin_conj_append` — Conjunction distributes over list append
* `fin_conj_boxn` — Box distributes over n-ary conjunction
* `max_imp_ax` — Maximal consistency implies consistency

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
-- § 1. Semantic Consistency
------------------------------------------------------------------------------

universe v in
/--
A set of axioms AX is **semantically consistent** if it does not globally entail falsehood.
In other words, there exists a model where all axioms in AX are true at some world.
This is the semantic counterpart to syntactic consistency (not proving ⊥).

Universe-polymorphic: `sem_cons.{u}` quantifies over `Frame.{u}`. All cube axiom
sets are semantically consistent at every universe level, witnessed by the
one-element frame `PUnit.{u+1}`.
-/
def sem_cons (AX : Ctx) : Prop := ¬ (globalSemCsq.{v} AX Form.bot)

/-! ### Universe-polymorphic one-element witness frame

Every axiom schema in the modal cube (T, B, 4, D, 5) is valid in the
one-element frame with the total accessibility relation.  This frame
lives at any universe level, providing universe-polymorphic `sem_cons`
proofs for all 16 cube axiom systems.
-/

/-- The one-element frame at universe `u` with total relation. -/
private def unitFrame.{u} : Frame.{u} := ⟨PUnit.{u+1}, fun _ _ => True⟩

/-- The unique world in `unitFrame`. -/
private abbrev star.{u} : PUnit.{u+1} := PUnit.unit

/-- T axiom `□ψ ⊃ ψ` is valid in the one-element frame. -/
private lemma unitForces_T.{u} (ψ : Form) (val : ℕ → PUnit.{u+1} → Prop) :
    forces unitFrame.{u} val star (□ψ ⊃ ψ) := fun h => h star trivial

/-- B axiom `ψ ⊃ □(◇ψ)` is valid in the one-element frame. -/
private lemma unitForces_B.{u} (ψ : Form) (val : ℕ → PUnit.{u+1} → Prop) :
    forces unitFrame.{u} val star (ψ ⊃ □(◇ψ)) := by
  intro hψ _ _
  show ¬ (∀ w, unitFrame.{u}.rel _ w → ¬ forces unitFrame val w ψ)
  intro hn; exact hn star trivial hψ

/-- 4 axiom `□ψ ⊃ □(□ψ)` is valid in the one-element frame. -/
private lemma unitForces_4.{u} (ψ : Form) (val : ℕ → PUnit.{u+1} → Prop) :
    forces unitFrame.{u} val star (□ψ ⊃ □(□ψ)) :=
  fun h _ _ _ _ => h star trivial

/-- D axiom `□ψ ⊃ ◇ψ` is valid in the one-element frame. -/
private lemma unitForces_D.{u} (ψ : Form) (val : ℕ → PUnit.{u+1} → Prop) :
    forces unitFrame.{u} val star (□ψ ⊃ ◇ψ) := by
  intro h
  show ¬ (∀ w, unitFrame.{u}.rel star w → ¬ forces unitFrame val w ψ)
  intro hn; exact hn star trivial (h star trivial)

/-- 5 axiom `◇ψ ⊃ □(◇ψ)` is valid in the one-element frame. -/
private lemma unitForces_5.{u} (ψ : Form) (val : ℕ → PUnit.{u+1} → Prop) :
    forces unitFrame.{u} val star (◇ψ ⊃ □(◇ψ)) :=
  fun h _ _ => h

/-- Helper: derive `sem_cons` from axiom validity in the one-element frame. -/
private lemma sem_cons_of_unit_valid (AX : Ctx)
    (h : ∀ ax ∈ AX, ∀ (val : ℕ → unitFrame.{v}.states → Prop),
      forces unitFrame val star ax) :
    sem_cons.{v} AX := by
  rw [sem_cons, globalSemCsq]; push_neg
  exact ⟨unitFrame, fun _ _ => True, fun ax _ hax => h ax hax _, star, not_false⟩

/-- **Semantic Consistency of K**. -/
lemma sem_consK : sem_cons ∅ :=
  sem_cons_of_unit_valid ∅ (fun _ h => h.elim)

/-- **Semantic Consistency of T**. -/
lemma sem_consT : sem_cons TAxioms :=
  sem_cons_of_unit_valid TAxioms fun ax hax val => by obtain ⟨ψ, rfl⟩ := hax; exact unitForces_T ψ val

/-- **Semantic Consistency of S4** (T + 4). -/
lemma sem_consS4 : sem_cons S4Axioms :=
  sem_cons_of_unit_valid S4Axioms fun ax hax val => by
    simp only [S4Axioms, Set.mem_union, Set.mem_setOf_eq] at hax
    rcases hax with ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩
    · exact unitForces_T ψ val
    · exact unitForces_4 ψ val

/-- **Semantic Consistency of S5** (T + 5). -/
lemma sem_consS5 : sem_cons S5Axioms :=
  sem_cons_of_unit_valid S5Axioms fun ax hax val => by
    simp only [S5Axioms, Set.mem_union, Set.mem_setOf_eq] at hax
    rcases hax with ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩
    · exact unitForces_T ψ val
    · exact unitForces_5 ψ val

/-- **Semantic Consistency of KD**. -/
lemma sem_consKD : sem_cons KDAxioms :=
  sem_cons_of_unit_valid KDAxioms fun ax hax val => by obtain ⟨ψ, rfl⟩ := hax; exact unitForces_D ψ val

/-- **Semantic Consistency of K4**. -/
lemma sem_consK4 : sem_cons K4Axioms :=
  sem_cons_of_unit_valid K4Axioms fun ax hax val => by obtain ⟨ψ, rfl⟩ := hax; exact unitForces_4 ψ val

/-- **Semantic Consistency of KTB** (T + B). -/
lemma sem_consKTB : sem_cons KTBAxioms :=
  sem_cons_of_unit_valid KTBAxioms fun ax hax val => by
    simp only [KTBAxioms, Set.mem_union ] at hax
    rcases hax with ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩
    · exact unitForces_T ψ val
    · exact unitForces_B ψ val

/-- **Semantic Consistency of KB4** (B + 4). -/
lemma sem_consKB4 : sem_cons KB4Axioms :=
  sem_cons_of_unit_valid KB4Axioms fun ax hax val => by
    simp only [KB4Axioms, Set.mem_union ] at hax
    rcases hax with ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩
    · exact unitForces_B ψ val
    · exact unitForces_4 ψ val

/-- **Semantic Consistency of KB**. -/
lemma sem_consKB : sem_cons KBAxioms :=
  sem_cons_of_unit_valid KBAxioms fun ax hax val => by obtain ⟨ψ, rfl⟩ := hax; exact unitForces_B ψ val

/-- **Semantic Consistency of K5**. -/
lemma sem_consK5 : sem_cons K5Axioms :=
  sem_cons_of_unit_valid K5Axioms fun ax hax val => by obtain ⟨ψ, rfl⟩ := hax; exact unitForces_5 ψ val

/-- **Semantic Consistency of KD5** (D + 5). -/
lemma sem_consKD5 : sem_cons KD5Axioms :=
  sem_cons_of_unit_valid KD5Axioms fun ax hax val => by
    simp only [KD5Axioms, Set.mem_union ] at hax
    rcases hax with ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩
    · exact unitForces_D ψ val
    · exact unitForces_5 ψ val

/-- **Semantic Consistency of KD45** (D + 4 + 5). -/
lemma sem_consKD45 : sem_cons KD45Axioms :=
  sem_cons_of_unit_valid KD45Axioms fun ax hax val => by
    simp only [KD45Axioms, Set.mem_union ] at hax
    rcases hax with (⟨ψ, rfl⟩ | ⟨ψ, rfl⟩) | ⟨ψ, rfl⟩
    · exact unitForces_D ψ val
    · exact unitForces_4 ψ val
    · exact unitForces_5 ψ val

/-- **Semantic Consistency of KDB** (D + B). -/
lemma sem_consKDB : sem_cons KDBAxioms :=
  sem_cons_of_unit_valid KDBAxioms fun ax hax val => by
    simp only [KDBAxioms, Set.mem_union ] at hax
    rcases hax with ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩
    · exact unitForces_D ψ val
    · exact unitForces_B ψ val

/-- **Semantic Consistency of KD4** (D + 4). -/
lemma sem_consKD4 : sem_cons KD4Axioms :=
  sem_cons_of_unit_valid KD4Axioms fun ax hax val => by
    simp only [KD4Axioms, Set.mem_union ] at hax
    rcases hax with ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩
    · exact unitForces_D ψ val
    · exact unitForces_4 ψ val

/-- **Semantic Consistency of K45** (4 + 5). -/
lemma sem_consK45 : sem_cons K45Axioms :=
  sem_cons_of_unit_valid K45Axioms fun ax hax val => by
    simp only [K45Axioms, Set.mem_union ] at hax
    rcases hax with ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩
    · exact unitForces_4 ψ val
    · exact unitForces_5 ψ val

/-- **Semantic Consistency of KB5** (B + 5). -/
lemma sem_consKB5 : sem_cons KB5Axioms :=
  sem_cons_of_unit_valid KB5Axioms fun ax hax val => by
    simp only [KB5Axioms, Set.mem_union ] at hax
    rcases hax with ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩
    · exact unitForces_B ψ val
    · exact unitForces_5 ψ val

/--
**Syntactic consequence of semantic consistency**: If AX is semantically consistent,
then it doesn't prove ⊥. This follows from the soundness theorem.
-/
lemma nprfalse (AX : Ctx) (hax : sem_cons AX) : ¬ ProofK AX Form.bot := by
  have h1 : ¬ globalSemCsq AX Form.bot → ¬ ProofK AX Form.bot := by
    have h2 : ProofK AX Form.bot → globalSemCsq AX Form.bot := soundness AX Form.bot
    exact mt h2
  apply h1
  rw [sem_cons] at hax
  exact hax

/--
**Negation consistency**: In a consistent system, proving ¬φ excludes proving φ.
-/
lemma prnot_to_notpr (φ : Form) (AX : Ctx) (hax : sem_cons AX) :
  ProofK AX (∼φ) → ¬ ProofK AX φ := by
  intro h1
  by_contra h2
  -- From φ and ¬φ we can derive ⊥
  exact absurd (mp (mp pl5 contra_equiv_false) (mp (mp pl4 h2) h1)) (nprfalse AX hax)

/--
**Dual of negation consistency**: In a consistent system, proving φ excludes proving ¬φ.
-/
lemma pr_to_notprnot (φ : Form) (AX : Ctx) (hax : sem_cons AX) :
  ProofK AX φ → ¬ ProofK AX (∼φ) := by
  have h1 := prnot_to_notpr φ AX hax
  intro h2
  apply mt h1
  push_neg
  exact h2

------------------------------------------------------------------------------
-- § 2. Finite Conjunctions
------------------------------------------------------------------------------

/--
**Finite conjunction operator**: Conjoin all formulas in a list.
- Empty list: ⊤ (trivially true)
- Non-empty: φ₁ ∧ φ₂ ∧ ... ∧ φₙ (right-associative)

This provides a syntactic way to express "all formulas in L hold simultaneously".
-/
def fin_conj : List Form → Form
  | []      => ⊤ₘ
  | (φ::φs) => φ & (fin_conj φs)

/-- Base case: empty conjunction is ⊤. -/
@[simp] lemma fin_conj_nil : fin_conj ([] : List Form) = ⊤ₘ := rfl

/-- Recursive case: conjoin head with tail. -/
@[simp] lemma fin_conj_cons (φ : Form) (L : List Form) :
  fin_conj (φ :: L) = φ & fin_conj L := rfl

-- Lemmas about finite conjunctions and provability

/-- **Contradiction**: The list [ψ, ¬ψ] proves its own negation. -/
lemma fin_conj_simp {Γ : Ctx} : ∀ ψ : Form, ProofK Γ (∼(fin_conj [ψ, ∼ψ])) := by
  intro ψ
  exact (not_and_subst phi_and_true).mpr not_contra

/--
**Implication-conjunction exchange**:
(φ ∧ L ⊃ ψ) ↔ (L ⊃ (φ ⊃ ψ))

This is the syntactic version of currying.
-/
lemma imp_conj_imp_imp {Γ : Ctx} {φ ψ : Form} {L : List Form} :
  ProofK Γ ((fin_conj (φ::L)) ⊃ ψ) ↔ ProofK Γ (fin_conj L ⊃ (φ ⊃ ψ)) := by
  constructor
  · intro h
    simp only [fin_conj] at h
    rw [and_right_imp] at h
    exact h
  · intro h
    simp only [fin_conj]
    rw [and_right_imp]
    exact h

/-- **Weakening for conjunctions**: If φ ∧ L ⊢ φ ⊃ b, then L ⊢ φ ⊃ b. -/
lemma fin_conj_cons_imp {Γ : Ctx} {φ b : Form} {L : List Form} :
  ProofK Γ (fin_conj (φ::L) ⊃ (φ ⊃ b)) → ProofK Γ (fin_conj L ⊃ (φ ⊃ b)) := by
  intro h
  rw [imp_conj_imp_imp] at h
  rw [imp_imp_iff_imp] at h
  exact h

/-
**Conjunction distributes over append**:
(fin_conj L' ∧ fin_conj L) ↔ fin_conj (L' ++ L)
-/
lemma fin_conj_append {Γ : Ctx} {L L' : List Form} :
  ProofK Γ ((fin_conj L' & fin_conj L) ⇔ (fin_conj (L' ++ L))) := by
  induction L' with
  | nil =>
    -- Base: ⊤ ∧ fin_conj L ↔ fin_conj L
    rw [fin_conj]
    exact mp (mp pl4 (cut (mp pl6 and_switch) (mp pl5 phi_and_true)))
      (cut (mp pl6 phi_and_true) (mp pl5 and_switch))
  | cons hd tl ih =>
    -- Step: use associativity and induction
    have h_assoc : Γ ⊢K (hd & fin_conj tl) ⋏ fin_conj L ⇔ hd & (fin_conj tl ⋏ fin_conj L) := by
      convert BasicModal.and_assoc using 1
    simp +zetaDelta at *
    -- Forward direction
    have hfwd : Γ ⊢K (hd ⋏ fin_conj tl ⋏ fin_conj L ⟹ hd ⋏ fin_conj (tl ++ L)) := by
      have h1 : Γ ⊢K (fin_conj tl ⋏ fin_conj L ⟹ fin_conj (tl ++ L)) :=
        and_elim_left ih
      have h2 : Γ ⊢K (hd ⋏ fin_conj tl ⋏ fin_conj L ⟹ hd ⋏ (fin_conj tl ⋏ fin_conj L)) :=
        and_elim_left h_assoc
      have h3 : Γ ⊢K (hd ⋏ (fin_conj tl ⋏ fin_conj L) ⟹ hd ⋏ fin_conj (tl ++ L)) :=
        imp_and_imp h1
      exact impl_chain2 h2 h3
    -- Backward direction
    have hbwd : Γ ⊢K (hd ⋏ fin_conj (tl ++ L) ⟹ hd ⋏ fin_conj tl ⋏ fin_conj L) := by
      have h1 : Γ ⊢K (fin_conj (tl ++ L) ⟹ fin_conj tl ⋏ fin_conj L) :=
        and_elim_right ih
      have h2 : Γ ⊢K (hd ⋏ fin_conj (tl ++ L) ⟹ hd ⋏ (fin_conj tl ⋏ fin_conj L)) :=
        imp_and_imp h1
      have h3 : Γ ⊢K (hd ⋏ (fin_conj tl ⋏ fin_conj L) ⟹ hd ⋏ fin_conj tl ⋏ fin_conj L) :=
        and_elim_right h_assoc
      exact impl_chain2 h2 h3
    exact and_intro hfwd hbwd

/--
**Empty conjunction doesn't prove falsity**: In a consistent system,
⊤ ⊃ ⊥ is not provable.
-/
lemma fin_conj_empty {AX : Ctx} {L : List Form} (hax : sem_cons AX) :
  L = [] → ¬ ProofK AX (fin_conj L ⊃ ⊥ₘ) := by
  intro h1
  subst h1
  by_contra h2
  -- From ⊤ ⊃ ⊥ and ⊤, derive ⊥
  have h3 : ProofK AX Form.bot := mp h2 identity
  exact (nprfalse AX hax) h3

/-- **Helper**: If all elements of L equal θ, then θ implies their conjunction. -/
lemma fin_conj_repeat_helper {AX : Ctx} {θ : Form} {L : List Form} :
  (∀ ψ ∈ L, ψ = θ) → ProofK AX (θ ⊃ fin_conj L) := by
  intro h1
  induction L with
  | nil => exact mp pl1 identity  -- θ ⊃ ⊤
  | cons hd tl ih =>
    simp at *
    obtain ⟨h1, h2⟩ := h1
    subst h1
    -- θ ⊃ (θ ∧ fin_conj tl)
    exact cut (mp double_imp pl4) (imp_and_and_imp (mp (mp pl4 identity) (ih h2)))

/--
**Repeated negation**: If L = [¬φ, ¬φ, ..., ¬φ] and we prove ¬(conjunction),
then we can prove φ.
-/
lemma fin_conj_repeat {AX : Ctx} {φ : Form} {L : List Form} (hax : sem_cons AX) :
  (∀ ψ ∈ L, ψ = ∼φ) → ProofK AX (∼(fin_conj L)) → ProofK AX φ := by
  intro h1 h2
  induction L with
  | nil =>
    -- Impossible: ¬⊤ proves φ, but ¬⊤ ≡ ⊥
    exact absurd (mp dne h2) (nprfalse AX hax)
  | cons hd tl _ =>
    simp at *
    obtain ⟨h1, h3⟩ := h1
    have h4 : ProofK AX ((∼φ) ⊃ fin_conj tl) := fin_conj_repeat_helper h3
    have h5 : ProofK AX ((∼(fin_conj tl)) ⊃ (∼∼φ)) := contrapos.mpr h4
    subst h1
    exact (mp (mp peirce_variant (contrapos.mpr (cut h5 dne)))
      (contrapos.mpr (cut ((demorgans.mp) (mp (mp pl6 (iff_not and_switch)) h2)) dne)))

/-- **Box distributes over binary conjunction**: □φ ∧ □ψ ⊢ □(φ ∧ ψ). -/
lemma fin_conj_box2 {AX : Ctx} {φ ψ : Form} :
  ProofK AX ((□φ & □ψ) ⊃ □(φ & ψ)) := by
  exact (mp double_imp (cut2 pl6 (cut pl5 (cut (mp kdist (nec pl4)) kdist))))

/--
**Box distributes over n-ary conjunction**:
□φ₁ ∧ ... ∧ □φₙ ⊢ □(φ₁ ∧ ... ∧ φₙ)
-/
lemma fin_conj_boxn {AX : Ctx} {L : List Form} :
  ProofK AX ((fin_conj (List.map (fun x => □x) L)) ⊃ (□(fin_conj L))) := by
  induction L with
  | nil => exact (mp pl1 (nec prtrue))  -- ⊤ ⊢ □⊤
  | cons hd tl ih => exact (cut (imp_and_imp ih) fin_conj_box2)

/-- **Technical helper**: If L has elements and Γ is empty, then L must be empty. -/
lemma listempty {Γ : Ctx} {L : List Form} :
  (∀ φ ∈ L, φ ∈ Γ) → Γ = ∅ → L = [] := by
  intro h1 h2
  by_contra h3
  obtain ⟨φ, h5⟩ := List.exists_mem_of_length_pos (List.length_pos_of_ne_nil h3)
  rw [h2] at h1
  exact absurd (h1 φ h5) (by simp)

------------------------------------------------------------------------------
-- § 3. Axiomatic Consistency
------------------------------------------------------------------------------

/--
**Finite axiomatic consistency**: A finite list L is AX-consistent if
its conjunction doesn't prove ⊥ in the system AX.
-/
def fin_ax_consist (AX : Ctx) (L : List Form) := ¬ (ProofK AX (fin_conj L ⊃ ⊥ₘ))

/--
**Axiomatic consistency**: A set Γ is AX-consistent if every finite subset L ⊆ Γ
is finitely AX-consistent.

This is the compactness property: Γ is consistent iff all its finite subsets are.
-/
def ax_consist (AX Γ : Ctx) :=
  ∀ L : List Form, (∀ ψ ∈ L, ψ ∈ Γ) → fin_ax_consist AX L

/--
**Maximal axiomatic consistency**: Γ is maximally AX-consistent if:
1. Γ is AX-consistent
2. Every proper superset of Γ is AX-inconsistent

Equivalently: Γ is a maximal element in the poset of consistent sets.
-/
def max_ax_consist (AX Γ : Ctx) :=
  ax_consist AX Γ ∧ (∀ Γ', Γ ⊂ Γ' → ¬ ax_consist AX Γ')

/-- **Maximal consistency implies consistency**. -/
lemma max_imp_ax {AX Γ : Ctx} : max_ax_consist AX Γ → ax_consist AX Γ := by
  intro h1
  exact h1.left

end
