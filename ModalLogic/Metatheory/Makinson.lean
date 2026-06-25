/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen

# Makinson's Lifting Theorem, instantiated at S5; the S4.3 interpolation boundary

This file formalizes **Makinson's lifting theorem** for Craig interpolation and
instantiates it at S5. It also documents — as a negative result, not a gap —
why the same method cannot be seeded at S4.3.

## S4.3

S4.3 is the normal modal logic obtained by adding the **.3 axiom** (also called
the connectedness or weak linearity axiom) to S4:

  □(□φ ⊃ ψ) ⋎ □(□ψ ⊃ φ)

This axiom corresponds to the **weak connectedness** frame condition:
  ∀ x y z, R(x,y) ∧ R(x,z) → R(y,z) ∨ R(z,y)

S4.3 is sound and complete with respect to reflexive, transitive, and
weakly connected frames (connected pre-orders).

## Makinson's lifting theorem

**Theorem** (Makinson, 1971): Let `L` be a normal modal logic with the Craig
interpolation property, sound and complete on a frame class `𝓕`. Then every
consistent normal extension `L'` of `L` whose axioms are valid on `𝓕` also has
the Craig interpolation property.

This propagates interpolation *upward* from a base that already has it. It does
**not** manufacture interpolation for the base: `L` must possess CIP as a
hypothesis before anything can be lifted. The general lifting is `makinson`
below, stated with the base-CIP hypothesis explicit.

## Instantiation at S5

We instantiate the lifting with `L = S5`. S5 has Craig interpolation
(`InterpolationS5.lean`, sorry-free) and is sound and complete on universal
(equivalence-relation) frames, so every consistent normal extension of S5 valid
on that class inherits CIP. This yields `makinson_S5`.

## Why the method does NOT apply to S4.3

It is tempting to instantiate the lifting at `L = S4.3` (the logic of
reflexive, transitive, weakly connected frames). This is **impossible**, and
not for want of a construction: the seed hypothesis is false.

**S4.3 lacks the Craig interpolation property.** S4.3 is a modal counterpart of
Dummett's logic LC (the intermediate logic of linear Heyting algebras), and
Maksimova proved directly that interpolation fails for the modal counterparts
of Dummett's logic (Maksimova 1982). This instances her classification of the
extensions of S4, under which only finitely many have CIP and S4.3 is not among
them (Maksimova 1979); Kurucz–Wolter–Zakharyaschev (2024) sharpen it to the
whole family of normal logics over linear (weakly connected) transitive frames,
with bounded-depth logics such as S5 the only exceptions.

Concretely: there exist S4.3-valid implications `φ ⊃ ψ` for which no formula `θ`
over `vars φ ∩ vars ψ` satisfies both `⊢ φ ⊃ θ` and `⊢ θ ⊃ ψ`. No amalgamation
construction can produce such a `θ`, because it does not exist. The naive
product-model method (used for K and S5) fails here for a related reason: the
product of two weakly connected pre-orders need not be weakly connected
(squaring the chain `0 ≤ 1 ≤ 2` makes `(1,2)` and `(2,1)` both reachable from
`(0,0)` yet mutually incomparable, so the product validates S4 but refutes the
.3 axiom). A construction repairing this would be a *superamalgamation* of
weakly connected pre-orders; Maksimova's theorem entails none exists in general,
since its existence would contradict the failure of interpolation.

Accordingly, this file states **no** interpolation theorem for S4.3 and is free
of `sorry`. The earlier exploratory development (`craig_interpolation_S43` and
its amalgamation machinery in `MakinsonAmalgam` / `MakinsonFiniteAmalgam`) has
been removed: it attempted to prove a false statement, and its single remaining
`sorry` was load-bearing impossibility rather than an unfinished construction.

## Connection to the Modal Cube

- S4.3 extends S4 (= KT4), which is in the cube.
- S5 (= KT5 = KTB4) extends S4.3: the 5 axiom implies the .3 axiom in the
  presence of T (proved as `S5_proves_dotThree`).
- S5 interpolation (`InterpolationS5.lean`) is what the lifting is seeded with.

## References

- Makinson, D. "Some embedding theorems for modal logic." Notre Dame Journal of
  Formal Logic 12 (1971), 252–254.
- Maksimova, L.L. "Interpolation theorems in modal logics and amalgamable
  varieties of topo-Boolean algebras." Algebra and Logic 18 (1979).
- Maksimova, L.L. "Failure of the interpolation property in modal counterparts
  of Dummett's logic." Algebra and Logic 21(6) (1982), 690–694.
- Kurucz, A., Wolter, F., Zakharyaschev, M. "A non-uniform view of Craig
  interpolation in modal logics with linear frames." J. Symbolic Logic (2024);
  arXiv:2312.05929.
- Blackburn, de Rijke, Venema. *Modal Logic*. Cambridge University Press, 2001.
-/

import ModalLogic.Metatheory.CrossSystem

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
  refine ⟨⟨PUnit, fun _ _ => True⟩, fun _ _ => True, fun ax _ hax => ?_, PUnit.unit, not_false⟩
  simp only [S43Axioms, Set.mem_union] at hax
  rcases hax with (hS4 | hDot3)
  · simp only [S4Axioms, Set.mem_union, Set.mem_setOf_eq] at hS4
    rcases hS4 with (⟨φ, rfl⟩ | ⟨φ, rfl⟩)
    · exact fun h => h PUnit.unit trivial
    · exact fun h _ _ _ _ => h PUnit.unit trivial
  · obtain ⟨φ', ψ', rfl⟩ := hDot3
    unfold BasicModal.or neg
    simp only [forces]
    intro h u _ hbox_psi
    exfalso; apply h; intro u' _ hbox_phi
    exact hbox_psi u' trivial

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
    have hprf_φ : ProofK S43Axioms φ := fin_conj_repeat (sem_consS43 : sem_cons.{0} _) hL_subset hneg_conj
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
## § 7. Proof Transfer Between Axiom Systems
-/

/--
**Proof transfer**: If every axiom of `AX₁` is provable in `AX₂`,
then every `AX₁`-theorem is also an `AX₂`-theorem.
-/
theorem proofK_transfer {AX₁ AX₂ : Ctx} {φ : Form}
    (hax : ∀ ax ∈ AX₁, AX₂ ⊢K ax) (h : AX₁ ⊢K φ) : AX₂ ⊢K φ := by
  induction h with
  | hyp hmem => exact hax _ hmem
  | pl1 => exact pl1
  | pl2 => exact pl2
  | pl3 => exact pl3
  | pl4 => exact pl4
  | pl5 => exact pl5
  | pl6 => exact pl6
  | kdist => exact kdist
  | mp _ _ ih1 ih2 => exact mp ih1 ih2
  | nec _ ih => exact nec ih

/--
**S4.3 theorems are S5 theorems**: since every S4.3 axiom is S5-provable.
-/
theorem S43_to_S5 {φ : Form} (h : S43Axioms ⊢K φ) : S5Axioms ⊢K φ :=
  proofK_transfer (fun ax hax => S43_subset_S5_theorems ax hax) h

/-!
## § 8. S4.3 has no Craig interpolation (negative result)

S4.3 does **not** have the Craig interpolation property, so this file proves no
interpolation theorem for it. S4.3 is a modal counterpart of Dummett's logic LC,
and interpolation provably fails for that family (Maksimova 1982); the failure
extends to all normal logics over linear / weakly connected transitive frames
(Kurucz–Wolter–Zakharyaschev 2024), with bounded-depth logics such as S5 the
only exceptions.

The naive product-model method (which succeeds for K and S5) fails here for a
related reason: the Cartesian product of two weakly connected pre-orders need
not be weakly connected — the product of the chain {0 ≤ 1 ≤ 2} with itself has
worlds (1,2) and (2,1) reachable from (0,0) with neither reaching the other, so
the product validates S4 but refutes the .3 axiom. Repairing this would require
a superamalgamation of weakly connected pre-orders, which by Maksimova's theorem
does not exist in general (its existence would contradict the failure of CIP).

An earlier development here attempted to prove `craig_interpolation_S43` and its
supporting amalgamation lemmas (`MakinsonAmalgam`, `MakinsonFiniteAmalgam`).
That target is false; the development and its single load-bearing `sorry` have
been removed. A machine-checked witness to the failure (a valid `φ ⊃ ψ` with no
shared-vocabulary interpolant, via a bisimulation between two finite S4.3
models) is left as future work.
-/

/-!
## § 9. Makinson's lifting theorem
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
**Makinson's lifting theorem.** Let `B` be a base logic with the Craig
interpolation property (`hBaseCIP`), and let `AX ⊇ B` be an extension that
proves no more than `B` over implications relevant here — captured by the
reduction hypothesis `hReduce`, which says any `AX`-provable formula is already
`B`-provable. Then `AX` has the Craig interpolation property.

This is the faithful statement of the lifting: interpolation propagates from a
base that *already has it*. The base-CIP hypothesis `hBaseCIP` is essential and
cannot be discharged at S4.3, which lacks CIP (see § 8). It is discharged at S5
in `makinson_S5` below, using S5's own interpolation directly.

`hReduce` holds, for instance, whenever `B` is complete on a frame class `𝓕` and
every `AX`-axiom is valid on `𝓕` (cf. `AX_theorem_iff_S43_theorem` for the
S4.3 frame class); we leave it as a hypothesis so the lifting is stated
independently of any particular base. -/
theorem makinson (B AX : Ctx) (φ ψ : Form)
    (hext : B ⊆ AX)
    (hReduce : ∀ χ : Form, AX ⊢K χ → B ⊢K χ)
    (hBaseCIP : ∀ φ' ψ' : Form, B ⊢K (φ' ⊃ ψ') →
      ∃ θ : Form, (B ⊢K (φ' ⊃ θ)) ∧ (B ⊢K (θ ⊃ ψ')) ∧
        vars θ ⊆ vars φ' ∩ vars ψ')
    (h : AX ⊢K (φ ⊃ ψ)) :
    ∃ θ : Form, (AX ⊢K (φ ⊃ θ)) ∧ (AX ⊢K (θ ⊃ ψ)) ∧
      vars θ ⊆ vars φ ∩ vars ψ := by
  -- Reduce the AX-implication to the base, interpolate there, lift back.
  have h_B : B ⊢K (φ ⊃ ψ) := hReduce (φ ⊃ ψ) h
  obtain ⟨θ, h1, h2, hvars⟩ := hBaseCIP φ ψ h_B
  exact ⟨θ, weakening (fun _ ha => hext ha) h1,
            weakening (fun _ ha => hext ha) h2, hvars⟩

/--
**Makinson's theorem for S5**: S5 interpolation as a special case.

S5 *does* have Craig interpolation (`craig_interpolation_S5`), so the lifting is
legitimately seeded here. (This does not route through S4.3.) -/
theorem makinson_S5 (φ ψ : Form) (h : S5Axioms ⊢K (φ ⊃ ψ)) :
    ∃ θ : Form, (S5Axioms ⊢K (φ ⊃ θ)) ∧ (S5Axioms ⊢K (θ ⊃ ψ)) ∧
      vars θ ⊆ vars φ ∩ vars ψ :=
  craig_interpolation_S5 φ ψ h

end