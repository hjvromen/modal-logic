# Modal Logic in Lean 4

[![License](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-4.28.0-blue.svg)](https://leanprover.github.io/lean4/doc/)

A comprehensive formalization of normal modal propositional logic in [Lean 4](https://lean-lang.org/) with [Mathlib](https://leanprover-community.github.io/mathlib4_docs/), featuring **soundness and completeness proofs for all 15 normal modal logics** of the modal cube (16 axiom systems; KB4 and KB5 coincide), the **finite model property**, and **decidability**.

**~16,500 lines of Lean (core library; ~17,260 including root audit/example files) · `sorry`-free · Only the standard axioms `propext`, `Classical.choice`, `Quot.sound`**

## Highlights

- **Soundness and completeness** for all **15 distinct** normal modal logics obtainable from subsets of {T, B, 4, D, 5}, given as 16 axiom systems:
  K, KT, KB, K4, K5, KD, KTB, S4, KB4 = KB5, KDB, KD4, KD5, K45, KD45, S5 (the identity KB4 = KB5 is proved: `KB4_iff_KB5`)
- **Distinctness**: the fifteen logics are pairwise distinct (`CubeSeparation.cube_distinct`, in `Metatheory/Separation.lean`): for any two, an instance of T, B, 4, D or 5 is provable in one and refuted in the other by a frame of at most three worlds
- **Finite model property** via filtration for **all 16** axiom systems (15 logics): K, KT, KD, KB, S5, K4, S4, KD4, KTB, KDB, KB4, KB5, K5, KD5, K45, and KD45
- **Decidability** of **all 16** axiom systems (15 logics) as `DecidablePred` instances
- **Frame correspondence**: T ↔ Reflexive, B ↔ Symmetric, 4 ↔ Transitive, 5 ↔ Euclidean, D ↔ Serial
- **Undefinability** of irreflexivity
- **Craig interpolation** for all 15 cube logics, by one generic theorem (`CubeInterpolation.craig_interpolation_cube`, in `Metatheory/InterpolationCube.lean`); earlier direct proofs for K and S5 are kept
- **S4.3 lacks Craig interpolation**: a machine-checked *negative* result (`s43_no_interpolation`), using Maksimova's explicit witness and a finite countermodel — establishing that the cube's interpolation boundary is sharp
- **Beth definability** for all 15 cube logics (`CubeInterpolation.beth_definability_cube`), and directly for K and S5
- **Disjunction property**: formal proof that all 15 cube logics lack the disjunction property
- **`modal_decide` tactic**: a reflection-based decision tactic for K-validity via finite model checking
- **Universe-polymorphic semantics**: the core semantics (`Frame`, `forces`, `fValid`, `FValid`, `globalSemCsq`) and semantic consistency (`sem_cons`) are universe-polymorphic. The meta-theoretic results (canonical model, completeness) are stated at universe `0`, which suffices because the canonical witness frame lives in `Type 0`.
- **Local vs. global consequence** with concrete counterexamples
- **Full axiom audit** via `#print axioms` on every major theorem

## The Modal Cube

The project systematically covers every normal modal logic formed by combining five axiom schemas:

| Axiom | Schema | Frame Condition |
|-------|--------|-----------------|
| **T** | □φ → φ | Reflexivity |
| **B** | φ → □◇φ | Symmetry |
| **4** | □φ → □□φ | Transitivity |
| **D** | □φ → ◇φ | Seriality |
| **5** | ◇φ → □◇φ | Euclidean |

While 2⁵ = 32 subsets are possible, key collapse results (e.g., T implies D; T + 5 yields equivalence) reduce them to exactly **15 distinct logics** (16 axiom systems, since B + 4 ⊢ 5 and B + 5 ⊢ 4 make KB4 = KB5), all of which are formalized with full soundness and completeness.

```
          S5 = KTB45
         /    |    \
       S4    KTB   KB4
        \     |     /
         KT  KB   K4
          \  |  /
            K         ... + D and 5 extensions
```

## Project Structure

```
ModalLogic/
├── Syntax/
│   ├── Overview.lean           — Module overview: imports all syntax components
│   ├── Formula.lean            — Formula type, complexity, substitution
│   ├── Derived.lean            — Derived operators (¬, ∨, ◇, ↔) and notation
│   ├── ProofSystem.lean        — Hilbert-style proof system K
│   ├── BasicLemmas.lean        — Weakening, modus ponens, necessitation
│   ├── SyntaxLemmas.lean       — Derived rule toolkit
│   ├── DeductionTheorem.lean   — Deduction theorem (restricted form + counterexample)
├── Semantics/
│   ├── Overview.lean           — Module overview: imports all semantics components
│   ├── Frame.lean              — Frame definitions and relation properties
│   ├── Semantics.lean          — Frames, models, forcing, validity (universe-polymorphic)
│   ├── Soundness.lean          — Soundness theorem (all 16 axiom systems)
│   ├── Correspondence.lean     — Frame correspondence theory
│   ├── Definability.lean       — Definable frame properties
│   ├── Undefinability.lean     — Undefinability of irreflexivity
│   ├── Paths.lean              — Reachability and path theory
│   ├── FiniteModelProperty.lean — FMP via filtration (K)
│   ├── Decidability.lean       — Decidability of K-validity
│   ├── DecidabilityMore.lean   — FMP + decidability for T, KD, KB, S5
│   ├── FMPDecidabilityAll.lean — FMP + decidability for K4, S4, KD4, KTB, KDB, KB4, KB5
│   ├── FMPEuclidean.lean       — FMP + decidability for K5, KD5
│   ├── FMPCluster.lean         — FMP + decidability for K45, KD45
│   ├── LargestFiltration.lean  — Largest filtration infrastructure
│   ├── LocalConsequence.lean   — Local vs. global consequence
│   └── ModalDecide.lean        — `modal_decide` tactic for K-validity
├── Metatheory/
│   ├── Overview.lean           — Module overview: imports all metatheory components
│   ├── CompletenessOverview.lean — Documentation: completeness proof strategy overview
│   ├── MaximalDefs.lean         — Semantic consistency, finite conjunctions, axiomatic consistency
│   ├── MaximalLindenbaum.lean   — Key technical lemmas, Lindenbaum's lemma
│   ├── Maximal.lean            — Maximal consistent sets: derived properties and API
│   ├── Canonical.lean          — Canonical model and truth lemma
│   ├── CompletenessCube.lean    — Completeness for the classical cube
│   ├── CompletenessKDKB.lean   — Completeness for KD, KB
│   ├── CompletenessD5.lean     — Completeness for remaining logics
│   ├── CrossSystem.lean        — Cross-system proof transfer (S4.3 ↔ S5, etc.)
│   ├── Interpolation.lean      — Craig interpolation & Beth definability for K
│   ├── InterpolationS5.lean    — Craig interpolation for S5
│   ├── BethS5.lean             — Beth definability for S5
│   ├── InterpolationCube.lean  — Generic Craig interpolation, Beth definability and completeness; instances for all 15 logics
│   ├── Separation.lean         — The 15 logics are pairwise distinct (finite countermodels)
│   ├── Makinson.lean           — S4.3: axioms, completeness, interpolation boundary (name historical)
│   ├── S43NoInterpolation.lean — Machine-checked: S4.3 lacks Craig interpolation
│   ├── MaximalHelpers.lean     — Simplified API for maximal consistent sets
│   └── DisjunctionProperty.lean — All 15 cube logics lack the disjunction property
└── Cube.lean                   — Unified modal cube with hierarchy theorems
```

Additional files (repository root):
- **`ModalLogic.lean`** — Library aggregator (imports all modules)
- **`Axioms.lean`** — Runs `#print axioms` on every certified theorem to verify no `sorry` and only the standard axioms
- **`Collapse.lean`** — Axiom collapse results (e.g. T + 5 ⟹ equivalence)
- **`Examples.lean`** — Worked examples demonstrating the library

## Quick Start

### Prerequisites

- [Lean 4](https://lean-lang.org/lean4/doc/setup.html) (v4.28.0 or compatible)
- Mathlib4 (fetched automatically by Lake)

### Build

```bash
git clone <this-repo>
cd modal-logic
lake build
```

### Usage

```lean
import ModalLogic

open Modal

-- Define propositional variables
def p := Form.var 0
def q := Form.var 1

-- Prove theorems in K
example : ∅ ⊢K (p ⊃ p) := ProofK.identity
example : ∅ ⊢K (□(p ⊃ q) ⊃ (□p ⊃ □q)) := ProofK.kdist

-- Use necessitation
example (h : ∅ ⊢K p) : ∅ ⊢K □p := ProofK.nec h
```

## Craig Interpolation

The project proves **Craig interpolation** for all fifteen cube logics, and that it fails for S4.3:

### For K

> If `⊢K φ ⊃ ψ`, then there exists an interpolant `θ` with
> `vars θ ⊆ vars φ ∩ vars ψ`, `⊢K φ ⊃ θ`, and `⊢K θ ⊃ ψ`.

### For S5

> If `S5 ⊢ φ ⊃ ψ`, then there exists an interpolant `θ` with
> `vars θ ⊆ vars φ ∩ vars ψ`, `S5 ⊢ φ ⊃ θ`, and `S5 ⊢ θ ⊃ ψ`.

### For all fifteen cube logics

`CubeInterpolation.craig_interpolation_of_frames` proves interpolation for any axiom set `AX`
and frame class `C` such that (1) the canonical frame of `AX` is in `C`, (2) `AX` is sound for `C`,
and (3) `C` is closed under products of frames linked by a relation with the zig property.
`craig_interpolation_cube` checks these for each logic of the cube: the canonical frame satisfies
the frame condition of each of the logic's axioms (T, B, 4, D, 5); reflexivity, symmetry,
transitivity and Euclideanness are preserved by the product componentwise, and seriality is
preserved because of the zig property. The same hypotheses give completeness
(`completeness_cube`), and with closure under renaming variables, Beth definability
(`beth_definability_cube`). The results are known (Fitting and Kuznets 2015; Kuznets 2016);
the proof here follows the semantic route.

### S4.3 lacks Craig interpolation (machine-checked negative result)

The product-model method used for the cube logics **cannot** reach S4.3, because S4.3 does not have the Craig
interpolation property. S4.3 is a modal counterpart of Dummett's logic LC, and
interpolation provably fails for that family (Maksimova 1982); this is an
instance of Maksimova's classification of the extensions of S4, sharpened for
the linear-frame family by Kurucz–Wolter–Zakharyaschev (2024), with
bounded-depth logics such as S5 the only exceptions.

We formalize this as a machine-checked theorem `s43_no_interpolation`
(`Metatheory/S43NoInterpolation.lean`). Using Maksimova's explicit witness
(Theorem 1 of the 1982 paper), it exhibits an S4.3-valid implication with no
interpolant over the shared vocabulary. Validity follows the semantic argument
over reflexive–transitive–weakly-connected frames; non-interpolation is
witnessed by a finite S4.3 countermodel together with a bisimulation on the
shared vocabulary. The proof is `sorry`-free and depends only on the three
standard axioms.

The S4.3 file also records why the naive product-model method (which succeeds
for all fifteen cube logics) fails here: the product of two weakly connected pre-orders need
not be weakly connected (squaring the chain 0 ≤ 1 ≤ 2 makes (1,2) and (2,1)
incomparable yet both reachable from (0,0), validating S4 but refuting the .3
axiom). Repairing this would require a superamalgamation of weakly connected
pre-orders, which by Maksimova's theorem does not exist.

The supporting S4.3 metatheory is also formalized: the .3 axiom and frame
correspondence, that S5 extends S4.3 (the 5 axiom implies .3), the canonical
frame properties (reflexivity, transitivity, weak connectedness), and
completeness of S4.3 for R-T-WC frames (`completeness_S43`).

The proof architecture includes:
- **V-bisimulation theory**: a bisimulation notion parameterized by variable set V
- **Product model construction**: combining two V-bisimilar models into one
- **Syntactic Craig interpolation**: the core theorem proved via the canonical model method
- **Semantic interpolation**: derived from the syntactic version via soundness + completeness
- **Craig interpolation theorem**: the standard formulation (K, S5, and generically for all 15 logics)
- **Beth definability**: implicit definability implies explicit definability (K, S5, and all 15 logics)
- **Product frame preservation**: reflexivity, symmetry, transitivity and Euclideanness componentwise; seriality via the zig property
- **Generalized V-bisimulation**: V-bisimulation machinery generalized to arbitrary axiom sets
- **S4.3 extension**: S5 proves the .3 axiom; S4.3 frame correspondence results

## Disjunction Property

The project includes a formal proof that **all 15 cube logics** do not have
the disjunction property:

> The disjunction property states: if `⊢ φ ∨ ψ`, then `⊢ φ` or `⊢ ψ`.

The counterexample is the law of excluded middle: `⊢ (p ∨ ¬p)` is provable
in every normal modal logic (it unfolds to `¬p → ¬p`), but neither `⊢ p`
nor `⊢ ¬p` is provable (by soundness + the one-element frame with
appropriate valuation). A general theorem `DP_fails_of_valid_in_unit_frame`
covers all axiom sets whose axioms are valid in the one-element frame,
from which the 16 individual results (one per axiom system) follow as one-liners.

## Proof Technique

Completeness is established via the **canonical model method**:

1. Assume a formula φ is not provable (⊬ φ)
2. Show {¬φ} is consistent
3. Extend to a maximal consistent set via **Lindenbaum's lemma** (using Zorn's lemma)
4. Construct the **canonical model** where worlds are maximal consistent sets
5. Prove the **truth lemma**: w ⊩ ψ iff ψ ∈ w
6. Obtain a countermodel, so φ is not valid (⊭ φ)

For logics beyond K, the canonical model's accessibility relation is shown to satisfy the required frame conditions (reflexivity, transitivity, etc.).

## Related Work

Mechanized metatheory for modal logic has been pursued in Coq, Isabelle/HOL,
Lean 3, and Lean 4.  The table below summarizes coverage of the closest
prior work; one-paragraph deltas follow.  The headline distinction of the
present development is **uniform soundness, completeness, finite model
property, and decidability for all 15 normal modal logics of the modal cube**,
together with **Craig interpolation and Beth definability for all 15 logics** and a **machine-checked proof that S4.3 lacks
Craig interpolation** — all in Lean 4 / Mathlib.

| Project | Prover | Logics covered | Completeness | FMP | Decidability | CIP |
|---|---|---|---|---|---|---|
| **This project** | Lean 4 / Mathlib | All 15 cube logics + S4.3 | ✓ (15) | ✓ (15) | ✓ (15) | ✓ (15); S4.3 *lacks* CIP (proved) |
| Girlando & Montesi (arXiv 2610.04511, 2026) | Lean 4 / CSLib | The 15 cube logics, defined semantically | ✗ | ✗ | ✗ | ✗ |
| Bentzen (CLAR 2021) | Lean 3 | K, T, S4, B, S5 | ✓ | ✗ | ✗ | ✗ |
| From, AFP 2018 / JLC 2025 | Isabelle/HOL | K to S5 (epistemic; abstract canonical model) | ✓ | ✗ | ✗ | ✗ |
| From (CPP 2025) | Isabelle/HOL | Synthetic-completeness framework | ✓ (framework) | ✗ | ✗ | ✗ |
| Benzmüller, Claus & Sultana (PxTP 2015) | Isabelle/HOL (HOL embedding) | The cube via inclusion proofs | n/a (uses Sahlqvist) | ✗ | ✗ | ✗ |
| Doczkal & Smolka (CPP 2012; JAR 2016; CPP 2018) | Coq/Ssreflect | K, K\*, CTL, PDL (incl. converse) | ✓ | ✓ | ✓ | ✗ |
| Obendrauf et al. (ITP 2024) | Lean 4 / Mathlib | Coalition logic with common knowledge | ✓ | n/a | n/a | ✗ |
| Wu & Goré (ITP 2019) | Lean 3 | K, KT, S4 (tableaux) | ✓ | — | ✓ (verified decision procedures) | ✗ |
| Férée, van der Giessen, van Gool & Shillito (IJCAR 2024) | Coq | K, GL, iSL | — | — | — | ✓ uniform interpolation (implies Craig) |

- **Bentzen** (Lean 3, CLAR 2021, LNAI 13040 pp. 459–467; repo `bbentzen/mpl`)
  formalizes a Henkin-style completeness proof for S5 in a Mendelson-style
  Hilbert system; the source covers K, T, S4, B, and S5 by adding/removing
  axioms.  No FMP, decidability, or interpolation.  The present project
  is in Lean 4, covers the full 15-logic cube uniformly, and adds FMP,
  decidability, and Craig interpolation.

- **Halkjær From** is the closest competitor.  Her *Epistemic Logic:
  Completeness of Modal Logics* (AFP 2018) proves completeness for K, T,
  KB, K4, S4, and S5 in Isabelle/HOL via a Henkin-style canonical model.
  Her *Formalized Soundness and Completeness of Epistemic and Public
  Announcement Logic* (JLC 2025, doi:10.1093/logcom/exae054) parameterizes
  the canonical model construction over an axiom set so that strong
  completeness for any K-to-S5 system in the family follows from a single
  abstract result, and lifts it to PAL.  Her *Isabelle/HOL Framework for
  Synthetic Completeness Proofs* (CPP 2025, pp. 171–186) gives a generic
  framework for synthetic completeness applicable across logics.  Our work
  is complementary in two respects: it is in Lean 4 / Mathlib (a different
  ecosystem), and it adds the finite model property, decidability instances,
  Craig interpolation for all 15 cube logics, and the machine-checked failure of
  interpolation for S4.3 — none of which are addressed by From.

- **Benzmüller, Claus & Sultana** (PxTP 2015, EPTCS 186, pp. 27–41)
  *Systematic Verification of the Modal Logic Cube in Isabelle/HOL*
  is the closest prior work in spirit: they verify the *inclusion
  relations* between the eight classical-cube logics in Isabelle/HOL via
  a shallow embedding into HOL, leveraging Sahlqvist completeness off the
  shelf rather than constructing canonical models.  Their goal is
  cube-internal hierarchy verification; ours is end-to-end metatheory
  (deep syntactic proof system, canonical model, soundness, completeness,
  FMP, decidability) for all 15 logics including the D and 5 extensions.

- **Doczkal & Smolka** (and Doczkal & Bard, CPP 2018) formalize
  constructive soundness, completeness, decidability, and the small-model
  property for K, K\*, CTL, and PDL (with and without converse) in
  Coq/Ssreflect, packaged as the `comp-dec-modal` coq-community library.
  Relevant references include *Constructive Completeness for Modal Logic
  with Transitive Closure* (CPP 2012, LNCS 7677, pp. 224–239) for K and K\*,
  *Completeness and Decidability Results for CTL in Constructive Type Theory*
  (JAR 2016, doi:10.1007/s10817-016-9361-9), and *Completeness and
  Decidability of Converse PDL in the Constructive Type Theory of Coq*
  (CPP 2018, pp. 42–52).  Their work emphasizes constructive,
  proof-theoretic decidability via tableau systems for richer logics
  (K\*, CTL, PDL); ours is classical, canonical-model based, and
  exhaustively covers the modal cube.

- **Obendrauf, Verbrugge, Hansen & Renne** *Lean Formalization of
  Completeness Proof for Coalition Logic with Common Knowledge*
  (ITP 2024, LIPIcs vol. 309, paper 28) is a recent Lean 4 / Mathlib
  formalization of coalition logic with common knowledge.  Their setting
  is multi-agent modal logic with group-knowledge operators; ours is
  single-agent and concentrates on the full cube and its meta-theory.
  The two efforts are largely complementary, and a multi-agent
  generalization is pursued in a companion project.

- Earlier formalizations of fragments of modal logic in Isabelle/HOL,
  Coq, and HOL Light (e.g., Berghofer, Tews, Lammich) target individual
  logics or specific results rather than the cube as a whole; we omit
  them from the table for brevity.

## References

### Textbook references
- Blackburn, de Rijke, and Venema. *Modal Logic*. Cambridge University Press, 2001.
- Chellas, Brian F. *Modal Logic: An Introduction*. Cambridge University Press, 1980.
- Hughes and Cresswell. *A New Introduction to Modal Logic*. Routledge, 1996.

### Mechanized metatheory of modal logic
- Bentzen, Bruno. *A Henkin-style completeness proof for the modal logic S5.*  In *Logic and Argumentation* (CLAR 2021), Springer LNAI 13040, pp. 459–467, 2021.  Source: https://github.com/bbentzen/mpl (Lean 3).
- Benzmüller, Christoph, Maximilian Claus, and Nik Sultana. *Systematic Verification of the Modal Logic Cube in Isabelle/HOL.*  EPTCS 186 (PxTP 2015), pp. 27–41, 2015.
- Doczkal, Christian and Gert Smolka. *Constructive Completeness for Modal Logic with Transitive Closure.*  CPP 2012, LNCS 7677, pp. 224–239.
- Doczkal, Christian and Gert Smolka. *Completeness and Decidability Results for CTL in Constructive Type Theory.*  *Journal of Automated Reasoning*, 2016, doi:10.1007/s10817-016-9361-9.
- Doczkal, Christian and Joachim Bard. *Completeness and Decidability of Converse PDL in the Constructive Type Theory of Coq.*  CPP 2018, pp. 42–52.
- From, Asta Halkjær. *Epistemic Logic: Completeness of Modal Logics.*  Archive of Formal Proofs, 2018.  https://isa-afp.org/entries/Epistemic_Logic.html
- From, Asta Halkjær. *Formalized Soundness and Completeness of Epistemic and Public Announcement Logic.*  *Journal of Logic and Computation*, vol. 35, no. 6, exae054, 2025, doi:10.1093/logcom/exae054.
- From, Asta Halkjær. *An Isabelle/HOL Framework for Synthetic Completeness Proofs.*  CPP 2025, pp. 171–186, doi:10.1145/3703595.3705882.
- Obendrauf, Sven, Rineke Verbrugge, Helle Hvid Hansen, and Bryan Renne. *Lean Formalization of Completeness Proof for Coalition Logic with Common Knowledge.*  ITP 2024, LIPIcs vol. 309, paper 28.

### Background for our specific results
- Maksimova, Larisa. *Interpolation theorems in modal logic and amalgamable varieties of topological Boolean algebras.*  Algebra and Logic, 18, 1979.
- Maksimova, Larisa. *Failure of the interpolation property in modal counterparts of Dummett's logic.*  Algebra and Logic, 21(6):690–694, 1982.  *(Primary source for the S4.3 non-interpolation result.)*
- Kurucz, Agi, Frank Wolter, and Michael Zakharyaschev. *A non-uniform view of Craig interpolation in modal logics with linear frames.*  Journal of Symbolic Logic, 2024; arXiv:2312.05929.

## License

Licensed under the Apache License, Version 2.0.
See [LICENSE](LICENSE) for details.

## Author

**Huub Vromen**
