/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen

# The `modal_decide` Tactic

This file provides a **computable decision procedure** for K-validity and
a reflection-based `modal_decide` tactic that automatically proves
K-validity of concrete modal formulas.

## Method

The tactic works by finite model checking up to the FMP bound.

## Main Definitions

- `checkKValid : Form → Bool` — computable K-validity checker
- `checkKValid_correct` — correctness: `checkKValid φ = true ↔ kValid φ`
- `modal_decide` — tactic for proving `∅ ⊢K φ` or `kValid φ`
-/

import ModalLogic.Semantics.Decidability
import ModalLogic.Metatheory.Canonical

namespace Modal

open Modal BasicModal BasicModal.ProofK

/-!
## § 1. Computable Enumeration
-/

/-- Enumerate all functions `Fin n → α` given a list of possible values. -/
def allFuns (vals : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n + 1 =>
    (allFuns vals n).flatMap fun f =>
    vals.map fun a =>
    fun i => if h : i.val < n then f ⟨i.val, h⟩ else a

def allBoolFins (n : Nat) : List (Fin n → Bool) := allFuns [true, false] n

def allRels (n : Nat) : List (Fin n → Fin n → Bool) :=
  allFuns (allBoolFins n) n

/-- Compute 1 + max variable index appearing in a formula.
    All variable lookups in `bForces` are for indices < `maxVar φ`. -/
def maxVar : Form → Nat
  | .bot => 0
  | .var n => n + 1
  | .and φ ψ => max (maxVar φ) (maxVar ψ)
  | .impl φ ψ => max (maxVar φ) (maxVar ψ)
  | .box φ => maxVar φ

/-!
## § 2. Computable Satisfiability and Validity Check
-/

/-- Check whether `φ` is satisfiable in some Bool-valued model on `Fin n`,
    providing valuations for all variable indices up to `maxVar φ`. -/
def checkSatN (φ : Form) (n : Nat) : Bool :=
  let nv := maxVar φ
  (allRels n).any fun rel =>
  (allFuns (allBoolFins n) nv).any fun vs =>
  (List.finRange n).any fun w =>
  bForces n rel (fun k w' => if h : k < nv then vs ⟨k, h⟩ w' else false) w φ

/-- Check satisfiability up to `N` worlds. -/
def checkSat (φ : Form) (N : Nat) : Bool :=
  (List.range (N + 1)).any fun n => checkSatN φ n

/-- **Computable K-validity checker**. -/
def checkKValid (φ : Form) : Bool :=
  let neg_φ := neg φ
  let bound := 2 ^ (subformulas neg_φ).length
  !checkSat neg_φ bound

/-!
## § 3. Enumeration Completeness
-/

lemma mem_allFuns {vals : List α} (f : Fin n → α)
    (hvals : ∀ a, a ∈ vals) : f ∈ allFuns vals n := by
  induction' n with n ih <;> simp_all [ allFuns ];
  · exact Subsingleton.elim _ _
  · refine' ⟨ fun i => f ⟨ i, by linarith [ Fin.is_lt i ] ⟩, f ⟨ n, by linarith ⟩, _ ⟩;
    funext i; simp only; split_ifs with h
    · congr
    · congr 1; exact Fin.ext (by simp; omega)

lemma mem_allBoolFins (f : Fin n → Bool) : f ∈ allBoolFins n :=
  mem_allFuns f (fun b => by cases b <;> simp)

/-- Every variable in `φ` has index less than `maxVar φ`. -/
lemma var_lt_maxVar {n : ℕ} {φ : Form} (h : n ∈ vars φ) : n < maxVar φ := by
  induction φ with
  | bot => simp [vars] at h
  | var m => simp [vars, maxVar] at h ⊢; omega
  | and φ ψ ih1 ih2 =>
    simp [vars] at h; rcases h with h | h
    · exact Nat.lt_of_lt_of_le (ih1 h) (le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih2 h) (le_max_right _ _)
  | impl φ ψ ih1 ih2 =>
    simp [vars] at h; rcases h with h | h
    · exact Nat.lt_of_lt_of_le (ih1 h) (le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih2 h) (le_max_right _ _)
  | box φ ih => simp [vars, maxVar] at h ⊢; exact ih h

/-!
## § 4. Correctness
-/

/-
bForces only depends on variables in the formula.
-/
private lemma bForces_eq_of_vars (n : Nat) (rel : Fin n → Fin n → Bool)
    (v₁ v₂ : Nat → Fin n → Bool) (w : Fin n) (φ : Form)
    (h : ∀ k ∈ vars φ, ∀ x : Fin n, v₁ k x = v₂ k x) :
    bForces n rel v₁ w φ = bForces n rel v₂ w φ := by
      induction φ generalizing w with
      | bot => rfl
      | var k => exact h k (Finset.mem_singleton.mpr rfl) w
      | and φ ψ ihφ ihψ =>
        simp only [bForces]
        rw [ihφ w (fun k hk x => h k (Finset.mem_union_left _ hk) x),
            ihψ w (fun k hk x => h k (Finset.mem_union_right _ hk) x)]
      | impl φ ψ ihφ ihψ =>
        simp only [bForces]
        rw [ihφ w (fun k hk x => h k (Finset.mem_union_left _ hk) x),
            ihψ w (fun k hk x => h k (Finset.mem_union_right _ hk) x)]
      | box φ ih =>
        simp only [bForces]
        congr 1; funext y; congr 1; exact ih y h

private lemma checkSatN_to_finNSat (φ : Form) (n : Nat) :
    checkSatN φ n = true → finNSatisfiable φ n := by
  intro h
  simp only [checkSatN, List.any_eq_true] at h
  obtain ⟨rel, _, vs, _, w, _, hbf⟩ := h
  rw [finNSatisfiable_iff_bool]
  exact ⟨rel, fun k w' => if h : k < maxVar φ then vs ⟨k, h⟩ w' else false, w, hbf⟩

private lemma finNSat_to_checkSatN (φ : Form) (n : Nat) :
    finNSatisfiable φ n → checkSatN φ n = true := by
  intro hsat
  rw [finNSatisfiable_iff_bool] at hsat
  obtain ⟨rel, v, w, hbf⟩ := hsat
  simp only [checkSatN, List.any_eq_true]
  -- Provide the relation
  refine ⟨rel, mem_allFuns rel (fun r => mem_allFuns r (fun b => by cases b <;> simp)), ?_⟩
  -- Provide the restricted valuation
  set nv := maxVar φ
  set vs : Fin nv → Fin n → Bool := fun ⟨k, hk⟩ => v k
  refine ⟨vs, mem_allFuns vs (fun f => mem_allBoolFins f), ?_⟩
  -- Provide the world
  refine ⟨w, List.mem_finRange w, ?_⟩
  -- Show bForces with restricted valuation equals bForces with original
  have heq : ∀ k ∈ vars φ, ∀ x : Fin n,
      (fun k w' => if h : k < nv then vs ⟨k, h⟩ w' else false) k x = v k x := by
    intro k hk x
    have hlt : k < nv := var_lt_maxVar hk
    simp only [hlt, dite_true]
    rfl
  rw [bForces_eq_of_vars n rel _ v w φ heq]
  exact hbf

private lemma checkSat_iff_bounded (φ : Form) (N : Nat) :
    checkSat φ N = true ↔ boundedSatisfiable φ N := by
  simp only [checkSat, boundedSatisfiable, List.any_eq_true]
  constructor
  · rintro ⟨n, hn, hsat⟩
    exact ⟨n, by rw [List.mem_range] at hn; omega, checkSatN_to_finNSat φ n hsat⟩
  · rintro ⟨n, hn, hsat⟩
    exact ⟨n, List.mem_range.mpr (by omega), finNSat_to_checkSatN φ n hsat⟩

/-- **Correctness of `checkKValid`**. -/
theorem checkKValid_correct (φ : Form) :
    checkKValid φ = true ↔ kValid φ := by
  simp only [checkKValid, Bool.not_eq_true']
  rw [kValid_iff_no_bounded_countermodel]
  constructor
  · intro h hsat
    have := (checkSat_iff_bounded _ _).mpr hsat
    simp_all
  · intro h
    by_contra hc
    push_neg at hc
    simp only [ne_eq, Bool.not_eq_false] at hc
    exact h ((checkSat_iff_bounded _ _).mp hc)

/-!
## § 5. The `modal_decide` Tactic
-/

/--
`modal_decide` proves goals of the form `∅ ⊢K φ` or `kValid φ` for concrete
modal formulas, using the computable decision procedure `checkKValid`.

**Note**: Practical only for small formulas due to the exponential FMP bound.
-/
syntax "modal_decide" : tactic
macro_rules
  | `(tactic| modal_decide) =>
    `(tactic| first
      | (apply completeness_K
         intro F v w
         exact (checkKValid_correct _).mp (by native_decide) F v w)
      | (exact (checkKValid_correct _).mp (by native_decide)))

end Modal