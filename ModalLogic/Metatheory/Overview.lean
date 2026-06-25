/-
Copyright (c) 2026 Huub Vromen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huub Vromen

# Metatheory Module

This file imports all metatheory-related components of the modal logic formalization.

## Contents

- **Maximal**: Maximal consistent sets and Lindenbaum's lemma
- **MaximalHelpers**: Helper lemmas for maximal consistent sets
- **Canonical**: Canonical model construction and truth lemma
- **CompletenessCube**: Completeness for the classical cube (K, KT, KB, K4, KTB, S4, KB4, S5)
- **CompletenessKDKB**: Completeness for KD and KB
- **CompletenessD5**: Completeness for KD5, KD45, KDB, KD4, K45, KB5
- **CompletenessOverview**: Documentation of the completeness proof strategy

## Additional Metatheory (not imported here to avoid circular dependencies)

- **Interpolation** (`ModalLogic.Metatheory.Interpolation`): Craig interpolation
  and Beth definability for K (fully proved). Imports `Overview.lean` and adds
  V-bisimulation theory, product model construction, canonical V-bisimulation,
  the Craig interpolation theorem, and Beth definability.

- **InterpolationS5** (`ModalLogic.Metatheory.InterpolationS5`): Craig interpolation
  for S5 (fully proved). Generalizes the V-bisimulation machinery to arbitrary axiom
  sets, proves that product frames preserve equivalence, and establishes both
  syntactic and semantic Craig interpolation for S5.

- **DisjunctionProperty** (`ModalLogic.Metatheory.DisjunctionProperty`): Formal proof
  that modal logic K does NOT have the disjunction property. Provides the definition
  of the disjunction property, the law of excluded middle as a counterexample, and
  semantic proofs that neither `p` nor `¬p` is a K-theorem.

- **Makinson** (`ModalLogic.Metatheory.Makinson`): Makinson's lifting theorem
  for Craig interpolation, instantiated at S5. Defines S4.3 = S4 + the .3 axiom
  (□(□φ → ψ) ∨ □(□ψ → φ)), proves semantic consistency, canonical frame
  properties (reflexive, transitive, weakly connected), completeness of S4.3
  for R-T-WC frames, that S5 extends S4.3, and frame correspondence. The lifting
  theorem (`makinson`) takes Craig interpolation for a base logic complete on a
  frame class as a hypothesis and transfers it to consistent extensions valid on
  that class; `makinson_S5` instantiates it using the sorry-free S5 result.
  Note: S4.3 itself does NOT have Craig interpolation (Maksimova 1982, on the
  modal counterparts of Dummett's logic; Kurucz–Wolter–Zakharyaschev 2024 for
  the K4.3 family), so the lifting cannot be seeded there. The file documents
  this boundary; it states no interpolation theorem for S4.3.

- **S43NoInterpolation** (`ModalLogic.Metatheory.S43NoInterpolation`): the
  machine-checked negative result `s43_no_interpolation` — S4.3 lacks Craig
  interpolation — via Maksimova's explicit witness, a finite S4.3 countermodel,
  and a bisimulation on the shared vocabulary. Sorry-free; depends only on the
  three standard axioms.
-/

import ModalLogic.Metatheory.Maximal
import ModalLogic.Metatheory.MaximalHelpers
import ModalLogic.Metatheory.Canonical
import ModalLogic.Metatheory.CompletenessCube
import ModalLogic.Metatheory.CompletenessKDKB
import ModalLogic.Metatheory.CompletenessD5
import ModalLogic.Metatheory.CompletenessOverview

/-!
# Metatheory of Modal Logic

This module provides the metatheoretic results for modal logic, primarily
soundness and completeness theorems for all 16 normal modal logics.

## Canonical Model Method

Completeness is established via the **canonical model method**:

1. Assume a formula φ is not provable (⊬ φ)
2. Show {¬φ} is consistent
3. Extend to a maximal consistent set via **Lindenbaum's lemma** (using Zorn's lemma)
4. Construct the **canonical model** where worlds are maximal consistent sets
5. Prove the **truth lemma**: w ⊩ ψ iff ψ ∈ w
6. Obtain a countermodel, so φ is not valid (⊭ φ)

## Coverage

Completeness is proven for all 16 distinct normal modal logics:

| Logic | Axioms | Frame Class | File |
|-------|--------|-------------|------|
| K | ∅ | All frames | `Canonical.lean` |
| KT | T | Reflexive | `Canonical.lean` |
| S4 | T+4 | Refl+Trans | `Canonical.lean` |
| S5 | T+B+4 | Equivalence | `Canonical.lean` |
| KD | D | Serial | `CompletenessKDKB.lean` |
| KB | B | Symmetric | `CompletenessKDKB.lean` |
| K4 | 4 | Transitive | `CompletenessCube.lean` |
| K5 | 5 | Euclidean | `CompletenessCube.lean` |
| KTB | T+B | Refl+Symm | `CompletenessCube.lean` |
| KB4 | B+4 | Symm+Trans | `CompletenessCube.lean` |
| KD5 | D+5 | Serial+Euclid | `CompletenessD5.lean` |
| KD45 | D+4+5 | Serial+Trans+Euclid | `CompletenessD5.lean` |
| KDB | D+B | Serial+Symm | `CompletenessD5.lean` |
| KD4 | D+4 | Serial+Trans | `CompletenessD5.lean` |
| K45 | 4+5 | Trans+Euclid | `CompletenessD5.lean` |
| KB5 | B+5 | Symm+Euclid | `CompletenessD5.lean` |

## Craig Interpolation

Craig interpolation for K is fully proved in `ModalLogic.Metatheory.Interpolation`.
The file includes V-bisimulation theory, product model construction, canonical
V-bisimulation (zig/zag), and the complete Craig interpolation theorem
(`craig_interpolation`) together with Beth definability (`beth_definability`).
All results are sorry-free.

## Craig Interpolation for S5

Craig interpolation for S5 is fully proved in `ModalLogic.Metatheory.InterpolationS5`.
Both syntactic (`syntactic_craig_interpolation_S5`) and semantic
(`semantic_craig_interpolation_S5`) versions are proved. The proof adapts the K
interpolation proof by:
1. Generalizing V-bisimulation machinery to arbitrary axiom sets
2. Proving that product frames preserve equivalence (reflexivity, symmetry, transitivity)
3. Showing S5 axioms are valid in equivalence frames for the soundness step
All results are sorry-free.

## Makinson lifting and the S4.3 boundary

Makinson's lifting theorem is formalized in `ModalLogic.Metatheory.Makinson`.
Given Craig interpolation for a base logic complete on a frame class, every
consistent extension valid on that class inherits it; `makinson_S5` instantiates
this with the sorry-free S5 result.

The lifting cannot be seeded at S4.3, because S4.3 does NOT have Craig
interpolation. S4.3 is a modal counterpart of Dummett's logic LC, and
interpolation provably fails for that family (Maksimova 1982); the failure
extends to all normal logics over linear/weakly-connected transitive frames
(Kurucz–Wolter–Zakharyaschev 2024), with bounded-depth logics such as S5 the
only exceptions. The naive product-model method also fails here, because the
product of two weakly connected pre-orders need not be weakly connected. The
Makinson file therefore states no interpolation theorem for S4.3 and is
sorry-free.

We additionally prove the negative result directly: `S43NoInterpolation`
(`ModalLogic.Metatheory.S43NoInterpolation`) contains `s43_no_interpolation`,
a machine-checked theorem that S4.3 lacks Craig interpolation, using
Maksimova's explicit witness, a finite S4.3 countermodel, and a bisimulation
on the shared vocabulary. It is sorry-free and depends only on the three
standard axioms.

## Disjunction Property

The disjunction property for K is formally refuted in
`ModalLogic.Metatheory.DisjunctionProperty`. The counterexample is the law of
excluded middle: `⊢K (p ∨ ¬p)` but neither `⊢K p` nor `⊢K ¬p`. All results
are sorry-free.
-/
