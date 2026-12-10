/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen

# Computable decision procedures for the fifteen cube logics

This file gives computable `DecidablePred` instances for the validity predicates
of all sixteen axiom systems (`kValid`, `tValid`, …, `kd45Valid`). Earlier versions
of `Decidability.lean`, `DecidabilityMore.lean`, `FMPDecidabilityAll.lean`,
`FMPEuclidean.lean` and `FMPCluster.lean` had `noncomputable` instances that decided
truth in each candidate model with `Classical.dec`; these were removed on
10 Dec 2026 in favour of the ones below.

For each logic we define a Boolean checker that enumerates all models on `Fin n`,
for `n` up to the bound `2 ^ |Sub(∼φ)|`, whose Boolean accessibility relation
satisfies the frame conditions of the logic, and evaluates `∼φ` with `bForces`.
The checker is proved correct against the existing bounded-countermodel theorems
(`…Valid_iff_no_bounded_countermodel`). The instances are then obtained by
`decidable_of_iff`.

The generic part (`checkSatNWith`, `checkSatWith`, `checkValidWith` and their
correctness theorems) is parameterised by a Boolean frame condition `cond` and
the corresponding `Prop`-valued condition `P`. The enumeration is exponential,
so the checkers are decision procedures in principle; they are not meant to be
run on anything but very small formulas.
-/

import ModalLogic.Semantics.FMPCluster
import ModalLogic.Semantics.ModalDecide

namespace Modal

open Modal BasicModal

/-!
## § 1. Generic checker
-/

/-- Check whether `φ` is satisfiable in some Bool-valued model on `Fin n`
    whose relation satisfies `cond`. -/
def checkSatNWith (cond : (n : Nat) → (Fin n → Fin n → Bool) → Bool)
    (φ : Form) (n : Nat) : Bool :=
  let nv := maxVar φ
  (allRels n).any fun rel =>
  cond n rel &&
  ((allFuns (allBoolFins n) nv).any fun vs =>
   (List.finRange n).any fun w =>
   bForces n rel (fun k w' => if h : k < nv then vs ⟨k, h⟩ w' else false) w φ)

/-- Check satisfiability up to `N` worlds. -/
def checkSatWith (cond : (n : Nat) → (Fin n → Fin n → Bool) → Bool)
    (φ : Form) (N : Nat) : Bool :=
  (List.range (N + 1)).any fun n => checkSatNWith cond φ n

/-- Check validity: no countermodel up to the filtration bound. -/
def checkValidWith (cond : (n : Nat) → (Fin n → Fin n → Bool) → Bool)
    (φ : Form) : Bool :=
  !checkSatWith cond (∼φ) (2 ^ (subformulas (∼φ)).length)

/-- `bForces` depends only on the variables of the formula. -/
theorem bForces_congr_vars (n : Nat) (rel : Fin n → Fin n → Bool)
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

/-- **Correctness of `checkSatNWith`.** -/
theorem checkSatNWith_iff (cond : (n : Nat) → (Fin n → Fin n → Bool) → Bool)
    (P : (n : Nat) → (Fin n → Fin n → Prop) → Prop)
    (hP : ∀ n (rel : Fin n → Fin n → Bool),
      cond n rel = true ↔ P n (fun i j => rel i j = true))
    (φ : Form) (n : Nat) :
    checkSatNWith cond φ n = true ↔
      ∃ rel : Fin n → Fin n → Prop, P n rel ∧
        ∃ (v : Nat → Fin n → Prop) (w : Fin n), forces ⟨Fin n, rel⟩ v w φ := by
  classical
  constructor
  · intro h
    simp only [checkSatNWith, List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨rel, _, hcond, vs, _, w, _, hbf⟩ := h
    exact ⟨_, (hP n rel).mp hcond, _, w, (bForces_iff_forces n rel _ w φ).mp hbf⟩
  · rintro ⟨rel, hPrel, v, w, hforces⟩
    -- Replace the `Prop`-valued relation and valuation by `Bool`-valued ones.
    obtain ⟨rb, hrb⟩ : ∃ rb : Fin n → Fin n → Bool, rel = fun i j => rb i j = true :=
      ⟨fun i j => decide (rel i j), by funext i j; simp⟩
    obtain ⟨vb, hvb⟩ : ∃ vb : Nat → Fin n → Bool, v = fun k x => vb k x = true :=
      ⟨fun k x => decide (v k x), by funext k x; simp⟩
    subst hrb hvb
    have hf : bForces n rb vb w φ = true := (bForces_iff_forces n rb vb w φ).mpr hforces
    have hcond : cond n rb = true := (hP n rb).mpr hPrel
    simp only [checkSatNWith, List.any_eq_true, Bool.and_eq_true]
    refine ⟨rb, mem_allFuns rb (fun r => mem_allFuns r (fun b => by cases b <;> simp)),
      hcond, ?_⟩
    refine ⟨fun (kk : Fin (maxVar φ)) (x : Fin n) => vb kk.val x,
      mem_allFuns _ (fun f => mem_allBoolFins f), w, List.mem_finRange w, ?_⟩
    rw [bForces_congr_vars n rb _ vb w φ]
    · exact hf
    · intro k hk x
      have hlt : k < maxVar φ := var_lt_maxVar hk
      simp [hlt]

/-- **Correctness of `checkSatWith`.** -/
theorem checkSatWith_iff (cond : (n : Nat) → (Fin n → Fin n → Bool) → Bool)
    (P : (n : Nat) → (Fin n → Fin n → Prop) → Prop)
    (hP : ∀ n (rel : Fin n → Fin n → Bool),
      cond n rel = true ↔ P n (fun i j => rel i j = true))
    (φ : Form) (N : Nat) :
    checkSatWith cond φ N = true ↔
      ∃ n, n ≤ N ∧ ∃ rel : Fin n → Fin n → Prop, P n rel ∧
        ∃ (v : Nat → Fin n → Prop) (w : Fin n), forces ⟨Fin n, rel⟩ v w φ := by
  simp only [checkSatWith, List.any_eq_true]
  constructor
  · rintro ⟨n, hn, hsat⟩
    exact ⟨n, by rw [List.mem_range] at hn; omega, (checkSatNWith_iff cond P hP φ n).mp hsat⟩
  · rintro ⟨n, hn, hsat⟩
    exact ⟨n, List.mem_range.mpr (by omega), (checkSatNWith_iff cond P hP φ n).mpr hsat⟩

/-- **Correctness of `checkValidWith`**, given the bounded-countermodel theorem
    of a logic and the shape of its bounded satisfiability predicate. -/
theorem checkValidWith_correct (cond : (n : Nat) → (Fin n → Fin n → Bool) → Bool)
    (P : (n : Nat) → (Fin n → Fin n → Prop) → Prop)
    (hP : ∀ n (rel : Fin n → Fin n → Bool),
      cond n rel = true ↔ P n (fun i j => rel i j = true))
    (Valid : Form → Prop) (bnd : Form → Nat → Prop)
    (hValid : ∀ φ, Valid φ ↔ ¬ bnd (∼φ) (2 ^ (subformulas (∼φ)).length))
    (hbnd : ∀ ψ N, bnd ψ N ↔
      ∃ n, n ≤ N ∧ ∃ rel : Fin n → Fin n → Prop, P n rel ∧
        ∃ (v : Nat → Fin n → Prop) (w : Fin n), forces ⟨Fin n, rel⟩ v w ψ)
    (φ : Form) :
    checkValidWith cond φ = true ↔ Valid φ := by
  rw [hValid, hbnd, ← checkSatWith_iff cond P hP]
  simp only [checkValidWith]
  cases checkSatWith cond (∼φ) (2 ^ (subformulas (∼φ)).length) <;> decide

/-!
## § 2. Boolean frame conditions
-/

/-- Reflexivity of a Boolean relation. -/
def bRefl (n : Nat) (r : Fin n → Fin n → Bool) : Bool :=
  decide (∀ x : Fin n, r x x = true)

/-- Symmetry of a Boolean relation. -/
def bSymm (n : Nat) (r : Fin n → Fin n → Bool) : Bool :=
  decide (∀ x y : Fin n, r x y = true → r y x = true)

/-- Transitivity of a Boolean relation. -/
def bTrans (n : Nat) (r : Fin n → Fin n → Bool) : Bool :=
  decide (∀ x y z : Fin n, r x y = true → r y z = true → r x z = true)

/-- Seriality of a Boolean relation. -/
def bSerial (n : Nat) (r : Fin n → Fin n → Bool) : Bool :=
  decide (∀ x : Fin n, ∃ y : Fin n, r x y = true)

/-- The Euclidean property of a Boolean relation. -/
def bEucl (n : Nat) (r : Fin n → Fin n → Bool) : Bool :=
  decide (∀ x y z : Fin n, r x y = true → r x z = true → r y z = true)

theorem bRefl_iff (n : Nat) (r : Fin n → Fin n → Bool) :
    bRefl n r = true ↔ Reflexive (fun i j : Fin n => r i j = true) :=
  ⟨fun h => of_decide_eq_true (p := ∀ x : Fin n, r x x = true) h,
   fun h => decide_eq_true (p := ∀ x : Fin n, r x x = true) h⟩

theorem bSymm_iff (n : Nat) (r : Fin n → Fin n → Bool) :
    bSymm n r = true ↔ Symmetric (fun i j : Fin n => r i j = true) :=
  ⟨fun h => of_decide_eq_true (p := ∀ x y : Fin n, r x y = true → r y x = true) h,
   fun h => decide_eq_true (p := ∀ x y : Fin n, r x y = true → r y x = true) h⟩

theorem bTrans_iff (n : Nat) (r : Fin n → Fin n → Bool) :
    bTrans n r = true ↔ Transitive (fun i j : Fin n => r i j = true) :=
  ⟨fun h => of_decide_eq_true
      (p := ∀ x y z : Fin n, r x y = true → r y z = true → r x z = true) h,
   fun h => decide_eq_true
      (p := ∀ x y z : Fin n, r x y = true → r y z = true → r x z = true) h⟩

theorem bSerial_iff (n : Nat) (r : Fin n → Fin n → Bool) :
    bSerial n r = true ↔ BasicModal.Serial (fun i j : Fin n => r i j = true) :=
  ⟨fun h => of_decide_eq_true (p := ∀ x : Fin n, ∃ y : Fin n, r x y = true) h,
   fun h => decide_eq_true (p := ∀ x : Fin n, ∃ y : Fin n, r x y = true) h⟩

theorem bEucl_iff (n : Nat) (r : Fin n → Fin n → Bool) :
    bEucl n r = true ↔ BasicModal.Euclidean (fun i j : Fin n => r i j = true) :=
  ⟨fun h => of_decide_eq_true
      (p := ∀ x y z : Fin n, r x y = true → r x z = true → r y z = true) h,
   fun h => decide_eq_true
      (p := ∀ x y z : Fin n, r x y = true → r x z = true → r y z = true) h⟩

/-!
## § 3. The fifteen logics (sixteen axiom systems)
-/

/-- K: no frame condition. -/
def condK (n : Nat) (_r : Fin n → Fin n → Bool) : Bool := true
def condT (n : Nat) (r : Fin n → Fin n → Bool) : Bool := bRefl n r
def condKD (n : Nat) (r : Fin n → Fin n → Bool) : Bool := bSerial n r
def condKB (n : Nat) (r : Fin n → Fin n → Bool) : Bool := bSymm n r
def condK4 (n : Nat) (r : Fin n → Fin n → Bool) : Bool := bTrans n r
def condK5 (n : Nat) (r : Fin n → Fin n → Bool) : Bool := bEucl n r
def condS4 (n : Nat) (r : Fin n → Fin n → Bool) : Bool := bRefl n r && bTrans n r
def condKD4 (n : Nat) (r : Fin n → Fin n → Bool) : Bool := bSerial n r && bTrans n r
def condKTB (n : Nat) (r : Fin n → Fin n → Bool) : Bool := bRefl n r && bSymm n r
def condKDB (n : Nat) (r : Fin n → Fin n → Bool) : Bool := bSerial n r && bSymm n r
def condKB4 (n : Nat) (r : Fin n → Fin n → Bool) : Bool := bSymm n r && bTrans n r
def condKB5 (n : Nat) (r : Fin n → Fin n → Bool) : Bool := bSymm n r && bEucl n r
def condKD5 (n : Nat) (r : Fin n → Fin n → Bool) : Bool := bSerial n r && bEucl n r
def condK45 (n : Nat) (r : Fin n → Fin n → Bool) : Bool := bTrans n r && bEucl n r
def condKD45 (n : Nat) (r : Fin n → Fin n → Bool) : Bool :=
  bSerial n r && (bTrans n r && bEucl n r)
def condS5 (n : Nat) (r : Fin n → Fin n → Bool) : Bool :=
  bRefl n r && (bSymm n r && bTrans n r)

theorem checkK_correct (φ : Form) : checkValidWith condK φ = true ↔ kValid φ :=
  checkValidWith_correct condK (fun _ _ => True)
    (fun n r => by simp [condK])
    kValid boundedSatisfiable kValid_iff_no_bounded_countermodel
    (fun ψ N => by simp only [boundedSatisfiable, finNSatisfiable, true_and, iff_self]) φ

theorem checkT_correct (φ : Form) : checkValidWith condT φ = true ↔ tValid φ :=
  checkValidWith_correct condT (fun _ rel => Reflexive rel)
    (fun n r => by simp only [condT, bRefl_iff, iff_self])
    tValid boundedRefSatisfiable tValid_iff_no_bounded_countermodel
    (fun ψ N => by simp only [boundedRefSatisfiable, finNRefSatisfiable, iff_self]) φ

theorem checkKD_correct (φ : Form) : checkValidWith condKD φ = true ↔ kdValid φ :=
  checkValidWith_correct condKD (fun _ rel => BasicModal.Serial rel)
    (fun n r => by simp only [condKD, bSerial_iff, iff_self])
    kdValid boundedSerialSatisfiable kdValid_iff_no_bounded_countermodel
    (fun ψ N => by simp only [boundedSerialSatisfiable, finNSerialSatisfiable, iff_self]) φ

theorem checkKB_correct (φ : Form) : checkValidWith condKB φ = true ↔ kbValid φ :=
  checkValidWith_correct condKB (fun _ rel => Symmetric rel)
    (fun n r => by simp only [condKB, bSymm_iff, iff_self])
    kbValid boundedSymmSatisfiable kbValid_iff_no_bounded_countermodel
    (fun ψ N => by simp only [boundedSymmSatisfiable, finNSymmSatisfiable, iff_self]) φ

theorem checkK4_correct (φ : Form) : checkValidWith condK4 φ = true ↔ k4Valid φ :=
  checkValidWith_correct condK4 (fun _ rel => Transitive rel)
    (fun n r => by simp only [condK4, bTrans_iff, iff_self])
    k4Valid boundedTransSatisfiable k4Valid_iff_no_bounded_countermodel
    (fun ψ N => by simp only [boundedTransSatisfiable, finNTransSatisfiable, iff_self]) φ

theorem checkK5_correct (φ : Form) : checkValidWith condK5 φ = true ↔ k5Valid φ :=
  checkValidWith_correct condK5 (fun _ rel => BasicModal.Euclidean rel)
    (fun n r => by simp only [condK5, bEucl_iff, iff_self])
    k5Valid boundedEuclidSatisfiable k5Valid_iff_no_bounded_countermodel
    (fun ψ N => by simp only [boundedEuclidSatisfiable, finNEuclidSatisfiable, iff_self]) φ

theorem checkS4_correct (φ : Form) : checkValidWith condS4 φ = true ↔ s4Valid φ :=
  checkValidWith_correct condS4 (fun _ rel => Reflexive rel ∧ Transitive rel)
    (fun n r => by simp only [condS4, Bool.and_eq_true, bRefl_iff, bTrans_iff, iff_self])
    s4Valid boundedRefTransSatisfiable s4Valid_iff_no_bounded_countermodel
    (fun ψ N => by
      simp only [boundedRefTransSatisfiable, finNRefTransSatisfiable, _root_.and_assoc, iff_self]) φ

theorem checkKD4_correct (φ : Form) : checkValidWith condKD4 φ = true ↔ kd4Valid φ :=
  checkValidWith_correct condKD4 (fun _ rel => BasicModal.Serial rel ∧ Transitive rel)
    (fun n r => by simp only [condKD4, Bool.and_eq_true, bSerial_iff, bTrans_iff, iff_self])
    kd4Valid boundedSerialTransSatisfiable kd4Valid_iff_no_bounded_countermodel
    (fun ψ N => by
      simp only [boundedSerialTransSatisfiable, finNSerialTransSatisfiable, _root_.and_assoc,
        iff_self]) φ

theorem checkKTB_correct (φ : Form) : checkValidWith condKTB φ = true ↔ ktbValid φ :=
  checkValidWith_correct condKTB (fun _ rel => Reflexive rel ∧ Symmetric rel)
    (fun n r => by simp only [condKTB, Bool.and_eq_true, bRefl_iff, bSymm_iff, iff_self])
    ktbValid boundedRefSymmSatisfiable ktbValid_iff_no_bounded_countermodel
    (fun ψ N => by
      simp only [boundedRefSymmSatisfiable, finNRefSymmSatisfiable, _root_.and_assoc, iff_self]) φ

theorem checkKDB_correct (φ : Form) : checkValidWith condKDB φ = true ↔ kdbValid φ :=
  checkValidWith_correct condKDB (fun _ rel => BasicModal.Serial rel ∧ Symmetric rel)
    (fun n r => by simp only [condKDB, Bool.and_eq_true, bSerial_iff, bSymm_iff, iff_self])
    kdbValid boundedSerialSymmSatisfiable kdbValid_iff_no_bounded_countermodel
    (fun ψ N => by
      simp only [boundedSerialSymmSatisfiable, finNSerialSymmSatisfiable, _root_.and_assoc,
        iff_self]) φ

theorem checkKB4_correct (φ : Form) : checkValidWith condKB4 φ = true ↔ kb4Valid φ :=
  checkValidWith_correct condKB4 (fun _ rel => Symmetric rel ∧ Transitive rel)
    (fun n r => by simp only [condKB4, Bool.and_eq_true, bSymm_iff, bTrans_iff, iff_self])
    kb4Valid boundedSymmTransSatisfiable kb4Valid_iff_no_bounded_countermodel
    (fun ψ N => by
      simp only [boundedSymmTransSatisfiable, finNSymmTransSatisfiable, _root_.and_assoc,
        iff_self]) φ

theorem checkKB5_correct (φ : Form) : checkValidWith condKB5 φ = true ↔ kb5Valid φ :=
  checkValidWith_correct condKB5 (fun _ rel => Symmetric rel ∧ BasicModal.Euclidean rel)
    (fun n r => by simp only [condKB5, Bool.and_eq_true, bSymm_iff, bEucl_iff, iff_self])
    kb5Valid boundedSymmEuclidSatisfiable kb5Valid_iff_no_bounded_countermodel
    (fun ψ N => by
      simp only [boundedSymmEuclidSatisfiable, finNSymmEuclidSatisfiable, _root_.and_assoc,
        iff_self]) φ

theorem checkKD5_correct (φ : Form) : checkValidWith condKD5 φ = true ↔ kd5Valid φ :=
  checkValidWith_correct condKD5
    (fun _ rel => BasicModal.Serial rel ∧ BasicModal.Euclidean rel)
    (fun n r => by simp only [condKD5, Bool.and_eq_true, bSerial_iff, bEucl_iff, iff_self])
    kd5Valid boundedSerialEuclidSatisfiable kd5Valid_iff_no_bounded_countermodel
    (fun ψ N => by
      simp only [boundedSerialEuclidSatisfiable, finNSerialEuclidSatisfiable, _root_.and_assoc,
        iff_self]) φ

theorem checkK45_correct (φ : Form) : checkValidWith condK45 φ = true ↔ k45Valid φ :=
  checkValidWith_correct condK45 (fun _ rel => Transitive rel ∧ BasicModal.Euclidean rel)
    (fun n r => by simp only [condK45, Bool.and_eq_true, bTrans_iff, bEucl_iff, iff_self])
    k45Valid boundedTransEuclidSatisfiable k45Valid_iff_no_bounded_countermodel
    (fun ψ N => by
      simp only [boundedTransEuclidSatisfiable, finNTransEuclidSatisfiable, _root_.and_assoc,
        iff_self]) φ

theorem checkKD45_correct (φ : Form) : checkValidWith condKD45 φ = true ↔ kd45Valid φ :=
  checkValidWith_correct condKD45
    (fun _ rel => BasicModal.Serial rel ∧ Transitive rel ∧ BasicModal.Euclidean rel)
    (fun n r => by
      simp only [condKD45, Bool.and_eq_true, bSerial_iff, bTrans_iff, bEucl_iff, iff_self])
    kd45Valid boundedSerialTransEuclidSatisfiable kd45Valid_iff_no_bounded_countermodel
    (fun ψ N => by
      simp only [boundedSerialTransEuclidSatisfiable, finNSerialTransEuclidSatisfiable,
        _root_.and_assoc, iff_self]) φ

theorem checkS5_correct (φ : Form) : checkValidWith condS5 φ = true ↔ s5Valid φ :=
  checkValidWith_correct condS5
    (fun _ rel => Reflexive rel ∧ Symmetric rel ∧ Transitive rel)
    (fun n r => by
      simp only [condS5, Bool.and_eq_true, bRefl_iff, bSymm_iff, bTrans_iff, iff_self])
    s5Valid boundedEquivSatisfiable s5Valid_iff_no_bounded_countermodel
    (fun ψ N => by
      simp only [boundedEquivSatisfiable, finNEquivSatisfiable]
      constructor
      · rintro ⟨n, hn, rel, hE, rest⟩
        refine ⟨n, hn, rel, ⟨hE.refl, ?_, ?_⟩, rest⟩
        · intro x y h; exact hE.symm h
        · intro x y z h1 h2; exact hE.trans h1 h2
      · rintro ⟨n, hn, rel, ⟨hr, hs, ht⟩, rest⟩
        refine ⟨n, hn, rel, ⟨hr, ?_, ?_⟩, rest⟩
        · intro x y h; exact hs h
        · intro x y z h1 h2; exact ht h1 h2) φ

/-!
## § 4. Computable `DecidablePred` instances
-/

instance decidable_kValid : DecidablePred kValid :=
  fun φ => decidable_of_iff _ (checkK_correct φ)
instance decidable_tValid : DecidablePred tValid :=
  fun φ => decidable_of_iff _ (checkT_correct φ)
instance decidable_kdValid : DecidablePred kdValid :=
  fun φ => decidable_of_iff _ (checkKD_correct φ)
instance decidable_kbValid : DecidablePred kbValid :=
  fun φ => decidable_of_iff _ (checkKB_correct φ)
instance decidable_k4Valid : DecidablePred k4Valid :=
  fun φ => decidable_of_iff _ (checkK4_correct φ)
instance decidable_k5Valid : DecidablePred k5Valid :=
  fun φ => decidable_of_iff _ (checkK5_correct φ)
instance decidable_s4Valid : DecidablePred s4Valid :=
  fun φ => decidable_of_iff _ (checkS4_correct φ)
instance decidable_kd4Valid : DecidablePred kd4Valid :=
  fun φ => decidable_of_iff _ (checkKD4_correct φ)
instance decidable_ktbValid : DecidablePred ktbValid :=
  fun φ => decidable_of_iff _ (checkKTB_correct φ)
instance decidable_kdbValid : DecidablePred kdbValid :=
  fun φ => decidable_of_iff _ (checkKDB_correct φ)
instance decidable_kb4Valid : DecidablePred kb4Valid :=
  fun φ => decidable_of_iff _ (checkKB4_correct φ)
instance decidable_kb5Valid : DecidablePred kb5Valid :=
  fun φ => decidable_of_iff _ (checkKB5_correct φ)
instance decidable_kd5Valid : DecidablePred kd5Valid :=
  fun φ => decidable_of_iff _ (checkKD5_correct φ)
instance decidable_k45Valid : DecidablePred k45Valid :=
  fun φ => decidable_of_iff _ (checkK45_correct φ)
instance decidable_kd45Valid : DecidablePred kd45Valid :=
  fun φ => decidable_of_iff _ (checkKD45_correct φ)
instance decidable_s5Valid : DecidablePred s5Valid :=
  fun φ => decidable_of_iff _ (checkS5_correct φ)

end Modal
