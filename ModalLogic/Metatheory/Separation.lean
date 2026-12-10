/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen

# The fifteen cube logics are pairwise distinct

`Collapse.lean` shows that the 32 subsets of {T, B, 4, D, 5} define at most fifteen
logics. This file shows that they define exactly fifteen: any two of them prove
different formulas (`cube_distinct`, `cube_theories_ne`).

## Method

For each logic `L` and each axiom `X` among T, B, 4, D, 5 we record

* `own L X`: `X` (instantiated at `p₀`) is one of `L`'s own axioms, so `L ⊢ X`;
* `clo L X`: `X` is provable in `L` (its closure under the collapses).

Whenever `clo L X = false`, `L ⊬ X` is proved by soundness: a finite frame (one to
three worlds) validates every axiom of `L` but refutes `X` at some world
(`not_provable_of_refuted`, the `refute_*` lemmas, and the six frames below).
Distinctness then follows from a finite table check (`table`, case by case with `decide`): for any
two different logics, one has an own axiom that the other does not prove.

The `clo` table records only what is needed for distinctness; that each `clo = true`
entry is actually provable is the content of `Collapse.lean` and the soundness
direction is not used here.
-/

import ModalLogic.Metatheory.Overview

open Modal
open BasicModal
open BasicModal.ProofK

namespace CubeSeparation

/-! ## § 1. The fifteen logics and the five axioms -/

/-- The fifteen normal modal logics of the cube (KB4 stands for KB4 = KB5). -/
inductive CubeLogic
  | K | KT | KB | K4 | K5 | KD | KTB | S4 | KB4 | KDB | KD4 | KD5 | K45 | KD45 | S5
  deriving DecidableEq

/-- The five axiom schemas. -/
inductive Ax
  | T | B | four | D | five
  deriving DecidableEq

/-- The axiom set of each logic. -/
def CubeLogic.ctx : CubeLogic → Ctx
  | .K => ∅
  | .KT => TAxioms
  | .KB => KBAxioms
  | .K4 => K4Axioms
  | .K5 => K5Axioms
  | .KD => KDAxioms
  | .KTB => KTBAxioms
  | .S4 => S4Axioms
  | .KB4 => KB4Axioms
  | .KDB => KDBAxioms
  | .KD4 => KD4Axioms
  | .KD5 => KD5Axioms
  | .K45 => K45Axioms
  | .KD45 => KD45Axioms
  | .S5 => S5Axioms

/-- Each axiom schema instantiated at the variable `p₀`. -/
def Ax.form : Ax → Form
  | .T => □ (Form.var 0) ⊃ Form.var 0
  | .B => Form.var 0 ⊃ □ (◇ (Form.var 0))
  | .four => □ (Form.var 0) ⊃ □ (□ (Form.var 0))
  | .D => □ (Form.var 0) ⊃ ◇ (Form.var 0)
  | .five => ◇ (Form.var 0) ⊃ □ (◇ (Form.var 0))

/-- `own L X`: `X` is one of `L`'s own axioms. -/
def own : CubeLogic → Ax → Bool
  | .KT, .T => true
  | .KB, .B => true
  | .K4, .four => true
  | .K5, .five => true
  | .KD, .D => true
  | .KTB, .T => true
  | .KTB, .B => true
  | .S4, .T => true
  | .S4, .four => true
  | .KB4, .B => true
  | .KB4, .four => true
  | .KDB, .D => true
  | .KDB, .B => true
  | .KD4, .D => true
  | .KD4, .four => true
  | .KD5, .D => true
  | .KD5, .five => true
  | .K45, .four => true
  | .K45, .five => true
  | .KD45, .D => true
  | .KD45, .four => true
  | .KD45, .five => true
  | .S5, .T => true
  | .S5, .five => true
  | _, _ => false

/-- `clo L X`: `X` is provable in `L` (own axioms plus the collapses of `Collapse.lean`). -/
def clo : CubeLogic → Ax → Bool
  | .KT, .T => true
  | .KT, .D => true
  | .KB, .B => true
  | .K4, .four => true
  | .K5, .five => true
  | .KD, .D => true
  | .KTB, .T => true
  | .KTB, .B => true
  | .KTB, .D => true
  | .S4, .T => true
  | .S4, .four => true
  | .S4, .D => true
  | .KB4, .B => true
  | .KB4, .four => true
  | .KB4, .five => true
  | .KDB, .D => true
  | .KDB, .B => true
  | .KD4, .D => true
  | .KD4, .four => true
  | .KD5, .D => true
  | .KD5, .five => true
  | .K45, .four => true
  | .K45, .five => true
  | .KD45, .D => true
  | .KD45, .four => true
  | .KD45, .five => true
  | .S5, .T => true
  | .S5, .B => true
  | .S5, .four => true
  | .S5, .D => true
  | .S5, .five => true
  | _, _ => false

/-! ## § 2. Soundness against a single frame -/

/-- `F` validates every axiom of `AX`. -/
def Validates (F : Frame.{0}) (AX : Ctx) : Prop :=
  ∀ ax ∈ AX, ∀ (v : ℕ → F.states → Prop) (x : F.states), forces F v x ax

theorem Validates.union {F : Frame.{0}} {A B : Ctx} (hA : Validates F A) (hB : Validates F B) :
    Validates F (A ∪ B) := by
  intro ax hax
  rcases (Set.mem_union _ _ _).mp hax with h | h
  · exact hA ax h
  · exact hB ax h

theorem validates_empty {F : Frame.{0}} : Validates F (∅ : Ctx) := by
  intro ax hax
  simp at hax

theorem validates_T {F : Frame.{0}} (hr : ∀ w : F.states, F.rel w w) : Validates F TAxioms := by
  intro ax hax v x
  obtain ⟨ψ, rfl⟩ := hax
  exact fun hb => hb x (hr x)

theorem validates_B {F : Frame.{0}} (hs : ∀ w u : F.states, F.rel w u → F.rel u w) :
    Validates F KBAxioms := by
  intro ax hax v x
  obtain ⟨ψ, rfl⟩ := hax
  intro hψ y hxy
  show ¬ (∀ w, F.rel y w → ¬ forces F v w ψ)
  intro hn
  exact hn x (hs x y hxy) hψ

theorem validates_4 {F : Frame.{0}}
    (ht : ∀ a b c : F.states, F.rel a b → F.rel b c → F.rel a c) : Validates F K4Axioms := by
  intro ax hax v x
  obtain ⟨ψ, rfl⟩ := hax
  exact fun h y hy z hz => h z (ht x y z hy hz)

theorem validates_D {F : Frame.{0}} (hs : ∀ w : F.states, ∃ u, F.rel w u) :
    Validates F KDAxioms := by
  intro ax hax v x
  obtain ⟨ψ, rfl⟩ := hax
  intro h
  show ¬ (∀ w, F.rel x w → ¬ forces F v w ψ)
  intro hn
  obtain ⟨y, hy⟩ := hs x
  exact hn y hy (h y hy)

theorem validates_5 {F : Frame.{0}}
    (he : ∀ a b c : F.states, F.rel a b → F.rel a c → F.rel b c) : Validates F K5Axioms := by
  intro ax hax v x
  obtain ⟨ψ, rfl⟩ := hax
  intro h y hxy
  show ¬ (∀ w, F.rel y w → ¬ forces F v w ψ)
  intro hn
  have h' : ¬ (∀ w, F.rel x w → ¬ forces F v w ψ) := h
  exact h' (fun w hxw hw => hn w (he x y w hxy hxw) hw)

/-- **Soundness against one frame.** If `F` validates `AX` and `φ` fails somewhere in `F`,
then `AX ⊬ φ`. -/
theorem not_provable_of_refuted {F : Frame.{0}} {AX : Ctx} (hF : Validates F AX) {φ : Form}
    (w : F.states) (h : ∃ v : ℕ → F.states → Prop, ¬ forces F v w φ) : ¬ (AX ⊢K φ) := by
  intro hp
  obtain ⟨v, hv⟩ := h
  exact hv (soundness AX φ hp F v (fun ax x hax => hF ax hax v x) w)

/-! ## § 3. Refuting each axiom from a failure of its frame condition -/

theorem refute_T {F : Frame.{0}} (w : F.states) (hw : ¬ F.rel w w) :
    ∃ v : ℕ → F.states → Prop, ¬ forces F v w (Ax.form .T) :=
  ⟨fun _ u => F.rel w u, fun h => hw (h (fun u hu => hu))⟩

theorem refute_D {F : Frame.{0}} (w : F.states) (hw : ∀ u, ¬ F.rel w u) :
    ∃ v : ℕ → F.states → Prop, ¬ forces F v w (Ax.form .D) :=
  ⟨fun _ _ => False, fun h => h (fun u hu => (hw u hu).elim) (fun u hu => (hw u hu).elim)⟩

theorem refute_B {F : Frame.{0}} (w u : F.states) (hwu : F.rel w u) (hnot : ¬ F.rel u w) :
    ∃ v : ℕ → F.states → Prop, ¬ forces F v w (Ax.form .B) := by
  refine ⟨fun _ z => z = w, ?_⟩
  intro h
  have h1 : ¬ (∀ z, F.rel u z → ¬ (z = w)) := h rfl u hwu
  exact h1 (fun z hz hzw => hnot (hzw ▸ hz))

theorem refute_4 {F : Frame.{0}} (w u z : F.states) (hwu : F.rel w u) (huz : F.rel u z)
    (hnot : ¬ F.rel w z) : ∃ v : ℕ → F.states → Prop, ¬ forces F v w (Ax.form .four) :=
  ⟨fun _ y => F.rel w y, fun h => hnot (h (fun y hy => hy) u hwu z huz)⟩

theorem refute_5 {F : Frame.{0}} (w u z : F.states) (hwu : F.rel w u) (hwz : F.rel w z)
    (hnot : ¬ F.rel u z) : ∃ v : ℕ → F.states → Prop, ¬ forces F v w (Ax.form .five) := by
  refine ⟨fun _ y => y = z, ?_⟩
  intro h
  have hdia : ¬ (∀ y, F.rel w y → ¬ (y = z)) := fun hn => hn z hwz rfl
  have h1 : ¬ (∀ y, F.rel u y → ¬ (y = z)) := h hdia u hwu
  exact h1 (fun y hy hyz => hnot (hyz ▸ hy))

/-! ## § 4. Six finite frames -/

/-- One world, no arrows: symmetric, transitive, Euclidean; neither reflexive nor serial. -/
abbrev deadF : Frame.{0} := ⟨Fin 1, fun _ _ => False⟩
/-- `0 → 1`, `1 → 1`: serial, transitive, Euclidean; not reflexive, not symmetric. -/
abbrev seF : Frame.{0} := ⟨Fin 2, fun _ b => b = 1⟩
/-- `0 ↔ 1`: serial, symmetric; not reflexive. -/
abbrev swapF : Frame.{0} := ⟨Fin 2, fun a b => a ≠ b⟩
/-- `0 ≤ 1`: reflexive, transitive; not symmetric, not Euclidean. -/
abbrev chainF : Frame.{0} := ⟨Fin 2, fun a b => a ≤ b⟩
/-- `0 – 1 – 2` with loops: reflexive, symmetric; not transitive, not Euclidean. -/
abbrev pathF : Frame.{0} := ⟨Fin 3, fun a b => a.val ≤ b.val + 1 ∧ b.val ≤ a.val + 1⟩
/-- `0 → 1` and the cluster `{1, 2}`: serial, Euclidean; not transitive. -/
abbrev euclF : Frame.{0} := ⟨Fin 3, fun a b => b ≠ 0 ∧ (a ≠ 0 ∨ b = 1)⟩

theorem dead_symm : ∀ w u : deadF.states, deadF.rel w u → deadF.rel u w := by
  have h : ∀ w u : Fin 1, False → False := by decide
  exact h
theorem dead_trans : ∀ a b c : deadF.states, deadF.rel a b → deadF.rel b c → deadF.rel a c := by
  have h : ∀ a b c : Fin 1, False → False → False := by decide
  exact h
theorem dead_eucl : ∀ a b c : deadF.states, deadF.rel a b → deadF.rel a c → deadF.rel b c := by
  have h : ∀ a b c : Fin 1, False → False → False := by decide
  exact h
theorem dead_irr : ¬ deadF.rel (0 : Fin 1) (0 : Fin 1) := by
  have h : ¬ False := by decide
  exact h
theorem dead_dead : ∀ u, ¬ deadF.rel (0 : Fin 1) u := by
  have h : ∀ u : Fin 1, ¬ False := by decide
  exact h

theorem se_serial : ∀ w : seF.states, ∃ u, seF.rel w u := by
  have h : ∀ w : Fin 2, ∃ u : Fin 2, u = 1 := by decide
  exact h
theorem se_trans : ∀ a b c : seF.states, seF.rel a b → seF.rel b c → seF.rel a c := by
  have h : ∀ a b c : Fin 2, b = 1 → c = 1 → c = 1 := by decide
  exact h
theorem se_eucl : ∀ a b c : seF.states, seF.rel a b → seF.rel a c → seF.rel b c := by
  have h : ∀ a b c : Fin 2, b = 1 → c = 1 → c = 1 := by decide
  exact h
theorem se_irr : ¬ seF.rel (0 : Fin 2) (0 : Fin 2) := by
  have h : ¬ ((0 : Fin 2) = 1) := by decide
  exact h
theorem se_01 : seF.rel (0 : Fin 2) (1 : Fin 2) := by
  have h : (1 : Fin 2) = 1 := by decide
  exact h
theorem se_not10 : ¬ seF.rel (1 : Fin 2) (0 : Fin 2) := by
  have h : ¬ ((0 : Fin 2) = 1) := by decide
  exact h

theorem swap_serial : ∀ w : swapF.states, ∃ u, swapF.rel w u := by
  have h : ∀ w : Fin 2, ∃ u : Fin 2, w ≠ u := by decide
  exact h
theorem swap_symm : ∀ w u : swapF.states, swapF.rel w u → swapF.rel u w := by
  have h : ∀ w u : Fin 2, w ≠ u → u ≠ w := by decide
  exact h
theorem swap_irr : ¬ swapF.rel (0 : Fin 2) (0 : Fin 2) := by
  have h : ¬ ((0 : Fin 2) ≠ 0) := by decide
  exact h

theorem chain_refl : ∀ w : chainF.states, chainF.rel w w := by
  have h : ∀ w : Fin 2, w ≤ w := by decide
  exact h
theorem chain_trans : ∀ a b c : chainF.states, chainF.rel a b → chainF.rel b c → chainF.rel a c := by
  have h : ∀ a b c : Fin 2, a ≤ b → b ≤ c → a ≤ c := by decide
  exact h
theorem chain_serial : ∀ w : chainF.states, ∃ u, chainF.rel w u := by
  have h : ∀ w : Fin 2, ∃ u : Fin 2, w ≤ u := by decide
  exact h
theorem chain_00 : chainF.rel (0 : Fin 2) (0 : Fin 2) := by
  have h : (0 : Fin 2) ≤ 0 := by decide
  exact h
theorem chain_01 : chainF.rel (0 : Fin 2) (1 : Fin 2) := by
  have h : (0 : Fin 2) ≤ 1 := by decide
  exact h
theorem chain_not10 : ¬ chainF.rel (1 : Fin 2) (0 : Fin 2) := by
  have h : ¬ ((1 : Fin 2) ≤ 0) := by decide
  exact h

theorem path_refl : ∀ w : pathF.states, pathF.rel w w := by
  have h : ∀ w : Fin 3, w.val ≤ w.val + 1 ∧ w.val ≤ w.val + 1 := by decide
  exact h
theorem path_symm : ∀ w u : pathF.states, pathF.rel w u → pathF.rel u w := by
  have h : ∀ w u : Fin 3, (w.val ≤ u.val + 1 ∧ u.val ≤ w.val + 1) →
      (u.val ≤ w.val + 1 ∧ w.val ≤ u.val + 1) := by decide
  exact h
theorem path_serial : ∀ w : pathF.states, ∃ u, pathF.rel w u := by
  have h : ∀ w : Fin 3, ∃ u : Fin 3, w.val ≤ u.val + 1 ∧ u.val ≤ w.val + 1 := by decide
  exact h
theorem path_01 : pathF.rel (0 : Fin 3) (1 : Fin 3) := by
  have h : (0 : Fin 3).val ≤ (1 : Fin 3).val + 1 ∧ (1 : Fin 3).val ≤ (0 : Fin 3).val + 1 := by decide
  exact h
theorem path_10 : pathF.rel (1 : Fin 3) (0 : Fin 3) := by
  have h : (1 : Fin 3).val ≤ (0 : Fin 3).val + 1 ∧ (0 : Fin 3).val ≤ (1 : Fin 3).val + 1 := by decide
  exact h
theorem path_12 : pathF.rel (1 : Fin 3) (2 : Fin 3) := by
  have h : (1 : Fin 3).val ≤ (2 : Fin 3).val + 1 ∧ (2 : Fin 3).val ≤ (1 : Fin 3).val + 1 := by decide
  exact h
theorem path_not02 : ¬ pathF.rel (0 : Fin 3) (2 : Fin 3) := by
  have h : ¬ ((0 : Fin 3).val ≤ (2 : Fin 3).val + 1 ∧ (2 : Fin 3).val ≤ (0 : Fin 3).val + 1) := by
    decide
  exact h

theorem eucl_serial : ∀ w : euclF.states, ∃ u, euclF.rel w u := by
  have h : ∀ w : Fin 3, ∃ u : Fin 3, u ≠ 0 ∧ (w ≠ 0 ∨ u = 1) := by decide
  exact h
theorem eucl_eucl : ∀ a b c : euclF.states, euclF.rel a b → euclF.rel a c → euclF.rel b c := by
  have h : ∀ a b c : Fin 3, (b ≠ 0 ∧ (a ≠ 0 ∨ b = 1)) → (c ≠ 0 ∧ (a ≠ 0 ∨ c = 1)) →
      (c ≠ 0 ∧ (b ≠ 0 ∨ c = 1)) := by decide
  exact h
theorem eucl_01 : euclF.rel (0 : Fin 3) (1 : Fin 3) := by
  have h : (1 : Fin 3) ≠ 0 ∧ ((0 : Fin 3) ≠ 0 ∨ (1 : Fin 3) = 1) := by decide
  exact h
theorem eucl_12 : euclF.rel (1 : Fin 3) (2 : Fin 3) := by
  have h : (2 : Fin 3) ≠ 0 ∧ ((1 : Fin 3) ≠ 0 ∨ (2 : Fin 3) = 1) := by decide
  exact h
theorem eucl_not02 : ¬ euclF.rel (0 : Fin 3) (2 : Fin 3) := by
  have h : ¬ ((2 : Fin 3) ≠ 0 ∧ ((0 : Fin 3) ≠ 0 ∨ (2 : Fin 3) = 1)) := by decide
  exact h

/-! ## § 5. Which frame validates which logic -/

theorem chain_K : Validates chainF (CubeLogic.ctx .K) :=
  validates_empty

theorem chain_K4 : Validates chainF (CubeLogic.ctx .K4) :=
  validates_4 chain_trans

theorem chain_KD : Validates chainF (CubeLogic.ctx .KD) :=
  validates_D chain_serial

theorem chain_KD4 : Validates chainF (CubeLogic.ctx .KD4) :=
  Validates.union (validates_D chain_serial) (validates_4 chain_trans)

theorem chain_KT : Validates chainF (CubeLogic.ctx .KT) :=
  validates_T chain_refl

theorem chain_S4 : Validates chainF (CubeLogic.ctx .S4) :=
  Validates.union (validates_T chain_refl) (validates_4 chain_trans)

theorem dead_K : Validates deadF (CubeLogic.ctx .K) :=
  validates_empty

theorem dead_K4 : Validates deadF (CubeLogic.ctx .K4) :=
  validates_4 dead_trans

theorem dead_K45 : Validates deadF (CubeLogic.ctx .K45) :=
  Validates.union (validates_4 dead_trans) (validates_5 dead_eucl)

theorem dead_K5 : Validates deadF (CubeLogic.ctx .K5) :=
  validates_5 dead_eucl

theorem dead_KB : Validates deadF (CubeLogic.ctx .KB) :=
  validates_B dead_symm

theorem dead_KB4 : Validates deadF (CubeLogic.ctx .KB4) :=
  Validates.union (validates_B dead_symm) (validates_4 dead_trans)

theorem eucl_K5 : Validates euclF (CubeLogic.ctx .K5) :=
  validates_5 eucl_eucl

theorem eucl_KD5 : Validates euclF (CubeLogic.ctx .KD5) :=
  Validates.union (validates_D eucl_serial) (validates_5 eucl_eucl)

theorem path_K : Validates pathF (CubeLogic.ctx .K) :=
  validates_empty

theorem path_KB : Validates pathF (CubeLogic.ctx .KB) :=
  validates_B path_symm

theorem path_KD : Validates pathF (CubeLogic.ctx .KD) :=
  validates_D path_serial

theorem path_KDB : Validates pathF (CubeLogic.ctx .KDB) :=
  Validates.union (validates_D path_serial) (validates_B path_symm)

theorem path_KT : Validates pathF (CubeLogic.ctx .KT) :=
  validates_T path_refl

theorem path_KTB : Validates pathF (CubeLogic.ctx .KTB) :=
  Validates.union (validates_T path_refl) (validates_B path_symm)

theorem se_K45 : Validates seF (CubeLogic.ctx .K45) :=
  Validates.union (validates_4 se_trans) (validates_5 se_eucl)

theorem se_K5 : Validates seF (CubeLogic.ctx .K5) :=
  validates_5 se_eucl

theorem se_KD : Validates seF (CubeLogic.ctx .KD) :=
  validates_D se_serial

theorem se_KD4 : Validates seF (CubeLogic.ctx .KD4) :=
  Validates.union (validates_D se_serial) (validates_4 se_trans)

theorem se_KD45 : Validates seF (CubeLogic.ctx .KD45) :=
  Validates.union (Validates.union (validates_D se_serial) (validates_4 se_trans)) (validates_5 se_eucl)

theorem se_KD5 : Validates seF (CubeLogic.ctx .KD5) :=
  Validates.union (validates_D se_serial) (validates_5 se_eucl)

theorem swap_KDB : Validates swapF (CubeLogic.ctx .KDB) :=
  Validates.union (validates_D swap_serial) (validates_B swap_symm)

/-! ## § 6. The 44 non-provability facts -/

theorem n_K_T : ¬ (CubeLogic.ctx .K ⊢K Ax.form .T) :=
  not_provable_of_refuted dead_K _ (refute_T (F := deadF) (0 : Fin 1) dead_irr)

theorem n_K_B : ¬ (CubeLogic.ctx .K ⊢K Ax.form .B) :=
  not_provable_of_refuted chain_K _ (refute_B (F := chainF) (0 : Fin 2) (1 : Fin 2) chain_01 chain_not10)

theorem n_K_four : ¬ (CubeLogic.ctx .K ⊢K Ax.form .four) :=
  not_provable_of_refuted path_K _ (refute_4 (F := pathF) (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) path_01 path_12 path_not02)

theorem n_K_D : ¬ (CubeLogic.ctx .K ⊢K Ax.form .D) :=
  not_provable_of_refuted dead_K _ (refute_D (F := deadF) (0 : Fin 1) dead_dead)

theorem n_K_five : ¬ (CubeLogic.ctx .K ⊢K Ax.form .five) :=
  not_provable_of_refuted chain_K _ (refute_5 (F := chainF) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) chain_01 chain_00 chain_not10)

theorem n_KT_B : ¬ (CubeLogic.ctx .KT ⊢K Ax.form .B) :=
  not_provable_of_refuted chain_KT _ (refute_B (F := chainF) (0 : Fin 2) (1 : Fin 2) chain_01 chain_not10)

theorem n_KT_four : ¬ (CubeLogic.ctx .KT ⊢K Ax.form .four) :=
  not_provable_of_refuted path_KT _ (refute_4 (F := pathF) (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) path_01 path_12 path_not02)

theorem n_KT_five : ¬ (CubeLogic.ctx .KT ⊢K Ax.form .five) :=
  not_provable_of_refuted chain_KT _ (refute_5 (F := chainF) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) chain_01 chain_00 chain_not10)

theorem n_KB_T : ¬ (CubeLogic.ctx .KB ⊢K Ax.form .T) :=
  not_provable_of_refuted dead_KB _ (refute_T (F := deadF) (0 : Fin 1) dead_irr)

theorem n_KB_four : ¬ (CubeLogic.ctx .KB ⊢K Ax.form .four) :=
  not_provable_of_refuted path_KB _ (refute_4 (F := pathF) (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) path_01 path_12 path_not02)

theorem n_KB_D : ¬ (CubeLogic.ctx .KB ⊢K Ax.form .D) :=
  not_provable_of_refuted dead_KB _ (refute_D (F := deadF) (0 : Fin 1) dead_dead)

theorem n_KB_five : ¬ (CubeLogic.ctx .KB ⊢K Ax.form .five) :=
  not_provable_of_refuted path_KB _ (refute_5 (F := pathF) (1 : Fin 3) (0 : Fin 3) (2 : Fin 3) path_10 path_12 path_not02)

theorem n_K4_T : ¬ (CubeLogic.ctx .K4 ⊢K Ax.form .T) :=
  not_provable_of_refuted dead_K4 _ (refute_T (F := deadF) (0 : Fin 1) dead_irr)

theorem n_K4_B : ¬ (CubeLogic.ctx .K4 ⊢K Ax.form .B) :=
  not_provable_of_refuted chain_K4 _ (refute_B (F := chainF) (0 : Fin 2) (1 : Fin 2) chain_01 chain_not10)

theorem n_K4_D : ¬ (CubeLogic.ctx .K4 ⊢K Ax.form .D) :=
  not_provable_of_refuted dead_K4 _ (refute_D (F := deadF) (0 : Fin 1) dead_dead)

theorem n_K4_five : ¬ (CubeLogic.ctx .K4 ⊢K Ax.form .five) :=
  not_provable_of_refuted chain_K4 _ (refute_5 (F := chainF) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) chain_01 chain_00 chain_not10)

theorem n_K5_T : ¬ (CubeLogic.ctx .K5 ⊢K Ax.form .T) :=
  not_provable_of_refuted dead_K5 _ (refute_T (F := deadF) (0 : Fin 1) dead_irr)

theorem n_K5_B : ¬ (CubeLogic.ctx .K5 ⊢K Ax.form .B) :=
  not_provable_of_refuted se_K5 _ (refute_B (F := seF) (0 : Fin 2) (1 : Fin 2) se_01 se_not10)

theorem n_K5_four : ¬ (CubeLogic.ctx .K5 ⊢K Ax.form .four) :=
  not_provable_of_refuted eucl_K5 _ (refute_4 (F := euclF) (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) eucl_01 eucl_12 eucl_not02)

theorem n_K5_D : ¬ (CubeLogic.ctx .K5 ⊢K Ax.form .D) :=
  not_provable_of_refuted dead_K5 _ (refute_D (F := deadF) (0 : Fin 1) dead_dead)

theorem n_KD_T : ¬ (CubeLogic.ctx .KD ⊢K Ax.form .T) :=
  not_provable_of_refuted se_KD _ (refute_T (F := seF) (0 : Fin 2) se_irr)

theorem n_KD_B : ¬ (CubeLogic.ctx .KD ⊢K Ax.form .B) :=
  not_provable_of_refuted chain_KD _ (refute_B (F := chainF) (0 : Fin 2) (1 : Fin 2) chain_01 chain_not10)

theorem n_KD_four : ¬ (CubeLogic.ctx .KD ⊢K Ax.form .four) :=
  not_provable_of_refuted path_KD _ (refute_4 (F := pathF) (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) path_01 path_12 path_not02)

theorem n_KD_five : ¬ (CubeLogic.ctx .KD ⊢K Ax.form .five) :=
  not_provable_of_refuted chain_KD _ (refute_5 (F := chainF) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) chain_01 chain_00 chain_not10)

theorem n_KTB_four : ¬ (CubeLogic.ctx .KTB ⊢K Ax.form .four) :=
  not_provable_of_refuted path_KTB _ (refute_4 (F := pathF) (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) path_01 path_12 path_not02)

theorem n_KTB_five : ¬ (CubeLogic.ctx .KTB ⊢K Ax.form .five) :=
  not_provable_of_refuted path_KTB _ (refute_5 (F := pathF) (1 : Fin 3) (0 : Fin 3) (2 : Fin 3) path_10 path_12 path_not02)

theorem n_S4_B : ¬ (CubeLogic.ctx .S4 ⊢K Ax.form .B) :=
  not_provable_of_refuted chain_S4 _ (refute_B (F := chainF) (0 : Fin 2) (1 : Fin 2) chain_01 chain_not10)

theorem n_S4_five : ¬ (CubeLogic.ctx .S4 ⊢K Ax.form .five) :=
  not_provable_of_refuted chain_S4 _ (refute_5 (F := chainF) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) chain_01 chain_00 chain_not10)

theorem n_KB4_T : ¬ (CubeLogic.ctx .KB4 ⊢K Ax.form .T) :=
  not_provable_of_refuted dead_KB4 _ (refute_T (F := deadF) (0 : Fin 1) dead_irr)

theorem n_KB4_D : ¬ (CubeLogic.ctx .KB4 ⊢K Ax.form .D) :=
  not_provable_of_refuted dead_KB4 _ (refute_D (F := deadF) (0 : Fin 1) dead_dead)

theorem n_KDB_T : ¬ (CubeLogic.ctx .KDB ⊢K Ax.form .T) :=
  not_provable_of_refuted swap_KDB _ (refute_T (F := swapF) (0 : Fin 2) swap_irr)

theorem n_KDB_four : ¬ (CubeLogic.ctx .KDB ⊢K Ax.form .four) :=
  not_provable_of_refuted path_KDB _ (refute_4 (F := pathF) (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) path_01 path_12 path_not02)

theorem n_KDB_five : ¬ (CubeLogic.ctx .KDB ⊢K Ax.form .five) :=
  not_provable_of_refuted path_KDB _ (refute_5 (F := pathF) (1 : Fin 3) (0 : Fin 3) (2 : Fin 3) path_10 path_12 path_not02)

theorem n_KD4_T : ¬ (CubeLogic.ctx .KD4 ⊢K Ax.form .T) :=
  not_provable_of_refuted se_KD4 _ (refute_T (F := seF) (0 : Fin 2) se_irr)

theorem n_KD4_B : ¬ (CubeLogic.ctx .KD4 ⊢K Ax.form .B) :=
  not_provable_of_refuted chain_KD4 _ (refute_B (F := chainF) (0 : Fin 2) (1 : Fin 2) chain_01 chain_not10)

theorem n_KD4_five : ¬ (CubeLogic.ctx .KD4 ⊢K Ax.form .five) :=
  not_provable_of_refuted chain_KD4 _ (refute_5 (F := chainF) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) chain_01 chain_00 chain_not10)

theorem n_KD5_T : ¬ (CubeLogic.ctx .KD5 ⊢K Ax.form .T) :=
  not_provable_of_refuted se_KD5 _ (refute_T (F := seF) (0 : Fin 2) se_irr)

theorem n_KD5_B : ¬ (CubeLogic.ctx .KD5 ⊢K Ax.form .B) :=
  not_provable_of_refuted se_KD5 _ (refute_B (F := seF) (0 : Fin 2) (1 : Fin 2) se_01 se_not10)

theorem n_KD5_four : ¬ (CubeLogic.ctx .KD5 ⊢K Ax.form .four) :=
  not_provable_of_refuted eucl_KD5 _ (refute_4 (F := euclF) (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) eucl_01 eucl_12 eucl_not02)

theorem n_K45_T : ¬ (CubeLogic.ctx .K45 ⊢K Ax.form .T) :=
  not_provable_of_refuted dead_K45 _ (refute_T (F := deadF) (0 : Fin 1) dead_irr)

theorem n_K45_B : ¬ (CubeLogic.ctx .K45 ⊢K Ax.form .B) :=
  not_provable_of_refuted se_K45 _ (refute_B (F := seF) (0 : Fin 2) (1 : Fin 2) se_01 se_not10)

theorem n_K45_D : ¬ (CubeLogic.ctx .K45 ⊢K Ax.form .D) :=
  not_provable_of_refuted dead_K45 _ (refute_D (F := deadF) (0 : Fin 1) dead_dead)

theorem n_KD45_T : ¬ (CubeLogic.ctx .KD45 ⊢K Ax.form .T) :=
  not_provable_of_refuted se_KD45 _ (refute_T (F := seF) (0 : Fin 2) se_irr)

theorem n_KD45_B : ¬ (CubeLogic.ctx .KD45 ⊢K Ax.form .B) :=
  not_provable_of_refuted se_KD45 _ (refute_B (F := seF) (0 : Fin 2) (1 : Fin 2) se_01 se_not10)

/-! ## § 7. Distinctness -/

/-- Own axioms are members of the axiom set. -/
theorem own_spec : ∀ (i : CubeLogic) (k : Ax), own i k = true → k.form ∈ i.ctx := by
  intro i k
  cases i <;> cases k <;> intro h
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨_, rfl⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨_, rfl⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨_, rfl⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨_, rfl⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨_, rfl⟩
  · exact absurd h (by decide)
  · exact Set.mem_union_left _ (⟨_, rfl⟩)
  · exact Set.mem_union_right _ (⟨_, rfl⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact Set.mem_union_left _ (⟨_, rfl⟩)
  · exact absurd h (by decide)
  · exact Set.mem_union_right _ (⟨_, rfl⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact Set.mem_union_left _ (⟨_, rfl⟩)
  · exact Set.mem_union_right _ (⟨_, rfl⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact Set.mem_union_right _ (⟨_, rfl⟩)
  · exact absurd h (by decide)
  · exact Set.mem_union_left _ (⟨_, rfl⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact Set.mem_union_right _ (⟨_, rfl⟩)
  · exact Set.mem_union_left _ (⟨_, rfl⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact Set.mem_union_left _ (⟨_, rfl⟩)
  · exact Set.mem_union_right _ (⟨_, rfl⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact Set.mem_union_left _ (⟨_, rfl⟩)
  · exact absurd h (by decide)
  · exact Set.mem_union_right _ (⟨_, rfl⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact Set.mem_union_left _ (Set.mem_union_right _ (⟨_, rfl⟩))
  · exact Set.mem_union_left _ (Set.mem_union_left _ (⟨_, rfl⟩))
  · exact Set.mem_union_right _ (⟨_, rfl⟩)
  · exact Set.mem_union_left _ (⟨_, rfl⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact Set.mem_union_right _ (⟨_, rfl⟩)

/-- Every `clo = false` entry is a genuine non-provability. -/
theorem nprov : ∀ (i : CubeLogic) (k : Ax), clo i k = false → ¬ (i.ctx ⊢K k.form) := by
  intro i k
  cases i <;> cases k <;> intro h
  · exact n_K_T
  · exact n_K_B
  · exact n_K_four
  · exact n_K_D
  · exact n_K_five
  · exact absurd h (by decide)
  · exact n_KT_B
  · exact n_KT_four
  · exact absurd h (by decide)
  · exact n_KT_five
  · exact n_KB_T
  · exact absurd h (by decide)
  · exact n_KB_four
  · exact n_KB_D
  · exact n_KB_five
  · exact n_K4_T
  · exact n_K4_B
  · exact absurd h (by decide)
  · exact n_K4_D
  · exact n_K4_five
  · exact n_K5_T
  · exact n_K5_B
  · exact n_K5_four
  · exact n_K5_D
  · exact absurd h (by decide)
  · exact n_KD_T
  · exact n_KD_B
  · exact n_KD_four
  · exact absurd h (by decide)
  · exact n_KD_five
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact n_KTB_four
  · exact absurd h (by decide)
  · exact n_KTB_five
  · exact absurd h (by decide)
  · exact n_S4_B
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact n_S4_five
  · exact n_KB4_T
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact n_KB4_D
  · exact absurd h (by decide)
  · exact n_KDB_T
  · exact absurd h (by decide)
  · exact n_KDB_four
  · exact absurd h (by decide)
  · exact n_KDB_five
  · exact n_KD4_T
  · exact n_KD4_B
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact n_KD4_five
  · exact n_KD5_T
  · exact n_KD5_B
  · exact n_KD5_four
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact n_K45_T
  · exact n_K45_B
  · exact absurd h (by decide)
  · exact n_K45_D
  · exact absurd h (by decide)
  · exact n_KD45_T
  · exact n_KD45_B
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- The finite check: for two different logics, one has an own axiom the other lacks. -/
theorem table : ∀ i j : CubeLogic, i ≠ j → ∃ k : Ax,
    (own i k = true ∧ clo j k = false) ∨ (own j k = true ∧ clo i k = false) := by
  intro i j h
  cases i <;> cases j <;>
    first
    | exact absurd rfl h
    | exact ⟨.T, by decide⟩
    | exact ⟨.B, by decide⟩
    | exact ⟨.four, by decide⟩
    | exact ⟨.D, by decide⟩
    | exact ⟨.five, by decide⟩

/-- **The fifteen cube logics are pairwise distinct**: for any two different logics
there is a formula (an instance of T, B, 4, D or 5) provable in one but not the other. -/
theorem cube_distinct (i j : CubeLogic) (h : i ≠ j) :
    ∃ φ : Form, ((i.ctx ⊢K φ) ∧ ¬ (j.ctx ⊢K φ)) ∨ ((j.ctx ⊢K φ) ∧ ¬ (i.ctx ⊢K φ)) := by
  obtain ⟨k, hk⟩ := table i j h
  refine ⟨k.form, ?_⟩
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨ProofK.hyp (own_spec i k h1), nprov j k h2⟩
  · exact Or.inr ⟨ProofK.hyp (own_spec j k h1), nprov i k h2⟩

/-- Corollary: different cube logics have different sets of theorems. -/
theorem cube_theories_ne (i j : CubeLogic) (h : i ≠ j) :
    (fun φ => i.ctx ⊢K φ) ≠ (fun φ => j.ctx ⊢K φ) := by
  intro heq
  obtain ⟨φ, hφ | hφ⟩ := cube_distinct i j h
  · exact hφ.2 (cast (congrFun heq φ) hφ.1)
  · exact hφ.2 (cast (congrFun heq φ).symm hφ.1)

end CubeSeparation
