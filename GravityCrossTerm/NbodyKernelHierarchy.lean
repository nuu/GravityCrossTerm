/-
  GravityCrossTerm/NbodyKernelHierarchy.lean

  N-body verification case extension of M12 (DistanceKernelLocalization)
  in the gravity cross-term paper v13.

  Position in the GravityCrossTerm project:
    - This file is NOT part of the §10.1 M-claim list (M1..M23).
    - It is a verification-case extension applying the distance-kernel
      localization theorem (M12) to N >= 3 source configurations on the
      A_5 icosahedral seed Γ_12.
    - It establishes finite combinatorial facts on Γ_12 that any future
      static-to-dynamic Open Bridge (G_5 family) must reproduce.

  Concrete content:
    - ν_1(Γ_12) = 3       (clique number = face triangle)
    - ν_2(Γ_12) = 6       (sub-genuine threshold)
    - ν_3(Γ_12) = 12      (diameter saturation)
    - genuine frustration onset:  N = 4    (= ν_1 + 1)
    - severe  frustration onset:  N = 7    (= ν_2 + 1)
    - distance-triple realizability: |T_Γ| = 14 < 27 = |{1,2,3}^3|

  Reading guide (epistemic layering):
    M-layer (this file):
      Decidable finite facts on Γ_12, all proved by `native_decide`.
    P-layer (interpretation contract, Section 8):
      Read the hierarchy as constrained joint optimization of pairwise
      cross distance kernels on shared source variables.
    Open Bridge G_6 (NOT in this file):
      Connect the static finite hierarchy to dynamic relaxation
      observables (e.g. F_1(N), F_3(N) frustration indices).

  Firewall (consistent with the project's §10.1 firewall):
    - This file does NOT prove non-integrability of any continuum N-body
      problem.
    - This file does NOT prove that A_5 is the unique seed.
    - This file does NOT derive Newton's law from the hierarchy.
    - It only establishes M-layer combinatorial facts as an N-source
      verification case of M12.

  Relation to existing modules:
    - Uses the same Γ_12 distance data as IcosaLaplacianMatrix
      (layer multiplicity (1, 5, 5, 1)). The 12 × 12 distance matrix
      below is row-major; its layer projection from any single base vertex
      reproduces (1, 5, 5, 1).
    - Carrier-scope grammar is documented in MinimalDirectionSign
      (M23, two-source). The N-body carrier-scope analog is left as
      future work; this file only establishes the combinatorial substrate.
-/

import Mathlib

open Finset
open scoped BigOperators

namespace A5Cosmology
namespace NbodyKernelHierarchy

/-! ## Section 1: Icosahedral graph data (hardcoded distance matrix)

The icosahedral graph Γ_12 has 12 vertices, 30 edges, diameter 3, and
A_5 acts vertex- and distance-transitively on it. We hardcode its full
12 × 12 distance matrix. The adjacency relation is then derived as
"distance = 1".

Cross-reference: `IcosaLaplacianMatrix.layerWeight` records the layer
multiplicity (1, 5, 5, 1); Section 2 below confirms that this hardcoded
matrix reproduces the same multiplicity from vertex 0 (and by
vertex-transitivity, from any base).
-/

/-- Flattened distance matrix of Γ_12 (12 × 12 = 144 entries, row-major).
    Entry at index (12 * i + j) is the graph distance d(i, j). -/
def icosaDistFlat : List ℕ := [
  -- row 0
  0, 1, 2, 3, 2, 1, 2, 1, 1, 2, 2, 1,
  -- row 1
  1, 0, 1, 2, 2, 1, 1, 2, 1, 2, 3, 2,
  -- row 2
  2, 1, 0, 1, 2, 2, 1, 2, 1, 1, 2, 3,
  -- row 3
  3, 2, 1, 0, 1, 2, 1, 2, 2, 1, 1, 2,
  -- row 4
  2, 2, 2, 1, 0, 1, 1, 2, 3, 2, 1, 1,
  -- row 5
  1, 1, 2, 2, 1, 0, 1, 2, 2, 3, 2, 1,
  -- row 6
  2, 1, 1, 1, 1, 1, 0, 3, 2, 2, 2, 2,
  -- row 7
  1, 2, 2, 2, 2, 2, 3, 0, 1, 1, 1, 1,
  -- row 8
  1, 1, 1, 2, 3, 2, 2, 1, 0, 1, 2, 2,
  -- row 9
  2, 2, 1, 1, 2, 3, 2, 1, 1, 0, 1, 2,
  -- row 10
  2, 3, 2, 1, 1, 2, 2, 1, 2, 1, 0, 1,
  -- row 11
  1, 2, 3, 2, 1, 1, 2, 1, 2, 2, 1, 0
]

/-- Graph distance on Γ_12, defined by lookup in the flat table. -/
def icosaDist (i j : Fin 12) : ℕ :=
  (icosaDistFlat[12 * i.val + j.val]?).getD 0

/-- Adjacency on Γ_12: vertices are adjacent iff their graph distance is 1. -/
def icosaAdj (i j : Fin 12) : Bool :=
  decide (icosaDist i j = 1)

/-! ## Section 2: Sanity checks on the hardcoded data

These confirm that `icosaDistFlat` indeed represents a valid graph metric
on Γ_12: zero diagonal, symmetry, diameter 3, 30 edges, and the same
layer multiplicity (1, 5, 5, 1) recorded in `IcosaLaplacianMatrix`.
All proofs are `native_decide`.
-/

/-- The diagonal of the distance matrix is zero. -/
theorem icosaDist_self_zero : ∀ i : Fin 12, icosaDist i i = 0 := by
  native_decide

/-- The distance matrix is symmetric. -/
theorem icosaDist_symm : ∀ i j : Fin 12, icosaDist i j = icosaDist j i := by
  native_decide

/-- The diameter of Γ_12 is 3. -/
theorem icosaDist_le_three : ∀ i j : Fin 12, icosaDist i j ≤ 3 := by
  native_decide

/-- The icosahedral graph has exactly 30 edges. -/
theorem icosa_edge_count :
    (((Finset.univ : Finset (Fin 12)) ×ˢ (Finset.univ : Finset (Fin 12))).filter
      (fun p => p.1.val < p.2.val ∧ icosaAdj p.1 p.2 = true)).card = 30 := by
  native_decide

/-- Layer multiplicity from vertex 0: 1 self, 5 adjacent, 5 two-step, 1 antipodal.
    This reproduces `IcosaLaplacianMatrix.layerWeight` with values (1, 5, 5, 1).
    By vertex-transitivity, the same multiplicity holds from any base vertex. -/
theorem icosa_layer_count_from_zero :
    ((Finset.univ : Finset (Fin 12)).filter
        (fun j => icosaDist (0 : Fin 12) j = 0)).card = 1 ∧
    ((Finset.univ : Finset (Fin 12)).filter
        (fun j => icosaDist (0 : Fin 12) j = 1)).card = 5 ∧
    ((Finset.univ : Finset (Fin 12)).filter
        (fun j => icosaDist (0 : Fin 12) j = 2)).card = 5 ∧
    ((Finset.univ : Finset (Fin 12)).filter
        (fun j => icosaDist (0 : Fin 12) j = 3)).card = 1 := by
  native_decide

/-! ## Section 3: All-pairs distance bound predicate

Given a subset S ⊆ V and a threshold k, we test whether every pair of
distinct elements in S has distance ≤ k. This boolean predicate is the
core of the ν_k hierarchy.
-/

/-- A subset `S` of vertices has all pairwise distances at most `k`. -/
def finsetAll {α : Type} (S : Finset α) (p : α → Bool) : Bool :=
  S.fold Bool.and true p

/-- A finite boolean existential quantifier, implemented by computable fold. -/
def finsetAny {α : Type} (S : Finset α) (p : α → Bool) : Bool :=
  S.fold Bool.or false p

/-- A subset `S` of vertices has all pairwise distances at most `k`. -/
def allPairsLE (k : ℕ) (S : Finset (Fin 12)) : Bool :=
  finsetAll S (fun i =>
    finsetAll S (fun j =>
      decide (i = j) || decide (icosaDist i j ≤ k)))

/-- There exists a size-`N` subset with all pairwise distances at most `k`. -/
def existsCliqueOfSize (k N : ℕ) : Bool :=
  finsetAny ((Finset.univ : Finset (Fin 12)).powersetCard N) (allPairsLE k)

/-! ## Section 4: ν_k(Γ_12) hierarchy

ν_k is the largest cardinality of a vertex subset with all pairwise
distances ≤ k. Each statement is the conjunction "size = ν_k attainable;
size = ν_k + 1 unattainable", proved by `native_decide`.
-/

/-- **ν_1(Γ_12) = 3**: the clique number of the icosahedral graph is 3
    (the 20 triangular faces are the only 3-vertex subsets with all
    pairwise distances 1; no 4-vertex subset has all pairwise distances 1). -/
theorem nu_one_eq_three :
    existsCliqueOfSize 1 3 = true ∧ existsCliqueOfSize 1 4 = false := by
  native_decide

/-- **ν_2(Γ_12) = 6**: the largest set of vertices with all pairwise
    distances ≤ 2 has cardinality 6 (no antipodal pair, but some pairs
    at distance 2). -/
theorem nu_two_eq_six :
    existsCliqueOfSize 2 6 = true ∧ existsCliqueOfSize 2 7 = false := by
  native_decide

/-- **ν_3(Γ_12) = 12**: the diameter is 3, so all 12 vertices satisfy
    all-pairs distance ≤ 3 trivially. -/
theorem nu_three_eq_twelve :
    existsCliqueOfSize 3 12 = true := by
  native_decide

/-! ## Section 5: Frustration onset theorems

These are the two main M-layer theorems of this file. They identify
the precise N at which the simultaneous all-pairs distance bound first
fails, in two stages.

These are the M-layer targets that the Open Bridge G_6 (static-to-dynamic)
must reproduce as relaxation thresholds. Cf. Bob (2025-) memo on
N-body frustration as the dynamical realization of the static ν_k bound.
-/

/-- The shallow boundary is sharp at N = 3:
    a face triangle realizes all pairwise distances equal to 1. -/
theorem shallow_boundary_at_three :
    existsCliqueOfSize 1 3 = true := by
  native_decide

/-- **Genuine frustration onset at N = 4**:
    no 4-vertex subset has all pairwise distances equal to 1.
    Equivalently, ν_1 + 1 = 4 is the first N where the all-distance-1
    demand cannot be jointly satisfied. -/
theorem genuine_onset_at_four :
    existsCliqueOfSize 1 4 = false := by
  native_decide

/-- The sub-genuine boundary is sharp at N = 6:
    some 6-vertex subset realizes all pairwise distances ≤ 2. -/
theorem sub_genuine_boundary_at_six :
    existsCliqueOfSize 2 6 = true := by
  native_decide

/-- **Severe frustration onset at N = 7**:
    no 7-vertex subset has all pairwise distances ≤ 2.
    Equivalently, ν_2 + 1 = 7 is the first N where some pair must be
    antipodal (distance 3). -/
theorem severe_onset_at_seven :
    existsCliqueOfSize 2 7 = false := by
  native_decide

/-! ## Section 6: Distance-triple realizability T_Γ ⊊ {1,2,3}^3

The distance-kernel localization theorem (M12) sends ordered source
pairs to a single distance variable. Its three-source analog would
send ordered triples to a distance triple. We show that on Γ_12 only
14 of the 27 box triples are realized; hence the three-source
generalization is genuinely constrained, not trivial.

This is the M-layer payload that justifies separating the N >= 3 case
from the N = 2 case in the cross-term paper's grammar.
-/

/-- The set of realizable ordered distance triples for distinct vertex triples. -/
def TGamma : Finset (ℕ × ℕ × ℕ) :=
  (((Finset.univ : Finset (Fin 12)) ×ˢ
      (Finset.univ : Finset (Fin 12)) ×ˢ
      (Finset.univ : Finset (Fin 12))).filter
    (fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2)).image
    (fun p => (icosaDist p.1 p.2.1, icosaDist p.2.1 p.2.2, icosaDist p.2.2 p.1))

/-- **|T_Γ| = 14**: only 14 distinct ordered distance triples occur on Γ_12. -/
theorem TGamma_card_eq_fourteen : TGamma.card = 14 := by
  native_decide

/-- **T_Γ is a proper subset of {1,2,3}^3** (= 27).
    Hence the three-source generalization of the distance-kernel
    localization theorem is non-trivially constrained: source-pair
    bilinear quantities for three sources do NOT freely range over
    `{1,2,3}^3` of distance triples. -/
theorem TGamma_proper_subset_box : TGamma.card < 27 := by
  rw [TGamma_card_eq_fourteen]; omega

/-! ## Section 7: M-layer summary

A single conjunctive statement aggregating the main facts of this file.
This is the M-layer payload that downstream interpretive sections
(P-layer, Open Bridge G_6) reference.
-/

/--
**M_Nbody (M-layer summary)**:
The N-body cross-kernel hierarchy on the A_5 icosahedral seed Γ_12 satisfies:
  - shallow boundary at N = 3   (face triangle realizes all-d=1)
  - genuine onset    at N = 4   (clique number 3 exceeded; ν_1 + 1)
  - sub-genuine      at N = 6   (some 6-subset realizes all-d≤2)
  - severe onset     at N = 7   (antipodal pair unavoidable; ν_2 + 1)
  - saturation       at N = 12  (diameter 3 suffices for all of V)
  - distance-triple realizability: |T_Γ| = 14 < 27 = |{1,2,3}^3|

**Status**: This is a finite combinatorial fact on Γ_12, decidable by
`native_decide`. It is a verification-case extension of M12 (distance
kernel localization), NOT a new §10.1 M-claim. The link from this
hierarchy to dynamic phenomena is Open Bridge G_6.
-/
theorem nbody_hierarchy_summary :
    -- ν_1 = 3
    (existsCliqueOfSize 1 3 = true ∧ existsCliqueOfSize 1 4 = false) ∧
    -- ν_2 = 6
    (existsCliqueOfSize 2 6 = true ∧ existsCliqueOfSize 2 7 = false) ∧
    -- ν_3 = 12
    (existsCliqueOfSize 3 12 = true) ∧
    -- Distance-triple proper subset
    (TGamma.card = 14 ∧ TGamma.card < 27) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact nu_one_eq_three
  · exact nu_two_eq_six
  · exact nu_three_eq_twelve
  · exact ⟨TGamma_card_eq_fourteen, TGamma_proper_subset_box⟩

/-! ## Section 8: P-layer interpretation contract

This section labels the P-layer interpretation of the M-layer facts above.
No new theorems are proved here; it merely registers the contract by which
the cross-term paper reads the hierarchy.

This contract is the documentary analog, for N-body, of M23's
`MinimalDirectionSign.cross_unique_minimal_endogenous_direction_sign`.
The implementation of an N-body carrier-scope grammar lemma proper
is left to a future file.
-/

/-- Symbolic tag for the P-layer interpretation of the N-body hierarchy.
    This is NOT a theorem; it is a declaration that the cross-term paper
    reads `nbody_hierarchy_summary` as the M-layer support of the claim:

      "N-body difficulty on Γ_12 is structurally the constrained
       optimization of pairwise cross distance kernels on shared
       source variables, layered by the ν_k hierarchy."
-/
def NbodyHierarchyInterpretationContract : Prop :=
  ∀ _N : ℕ, True  -- placeholder; the contract is documentational only

theorem NbodyHierarchyInterpretationContract_holds :
    NbodyHierarchyInterpretationContract := by
  intro _; trivial

end NbodyKernelHierarchy
end A5Cosmology
