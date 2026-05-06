/-
  IcosaNBodyFrustrationAudit.lean

  Minimal Lean audit for the N-body verification case inserted into the
  GravityCrossTerm paper.

  Purpose:
    The two-source distance-kernel localization theorem has the form

        B_Q(a,b) = h_Q(d(a,b)).

    Under the same linear-response quadratic grammar, the N-source
    configuration-dependent term is the pairwise cross-kernel sum

        I_Q^(N)(a_1,...,a_N) = sum_{i<j} h_Q(d(a_i,a_j)).

    This file does NOT formalize the analytic kernel h_Q itself.  Instead it
    audits the finite A_5 icosahedral seed obstruction that any such pairwise
    grammar must face: pairwise distance demands cannot be simultaneously
    saturated beyond graph-theoretic thresholds.

  M-layer payload:
    On the 12-vertex icosahedral seed Γ_12:
      * ν_1(Γ_12) = 3   -- all-pair nearest-neighbor saturation up to triples
      * ν_2(Γ_12) = 6   -- all-pair distance ≤ 2 up to six vertices
      * ν_3(Γ_12) = 12  -- diameter saturation
      * N = 4 is the first nearest-neighbor frustration onset.
      * N = 7 is the first antipodal-frustration onset.
      * The realizable ordered distance-triple image has cardinality 14 < 27.

  Epistemic firewall:
    * This does NOT prove non-integrability of the classical three-body problem.
    * This does NOT prove N-body chaos.
    * This does NOT prove A_5 uniqueness.
    * This does NOT derive Newtonian dynamics.
    * It is a finite combinatorial verification case for the cross-term grammar.

  Dynamic simulation bridge:
    The statement that a particular relaxation simulation realizes these
    thresholds as observed frustration onsets is an additional bridge, denoted
    in the paper as G_NB.  This file proves only the static finite thresholds.
-/

import Mathlib

open Finset
open scoped BigOperators

namespace A5Cosmology
namespace IcosaNBodyFrustrationAudit

/-! ## Section 1. Hardcoded icosahedral distance data -/

/-- The 12 vertices of the icosahedral seed. -/
abbrev V₁₂ := Fin 12

/-- All seed vertices. -/
def vertices : Finset V₁₂ := Finset.univ

/-- Flattened 12 × 12 graph-distance matrix of the icosahedral graph Γ_12.
    Entry `12 * i + j` is the graph distance from vertex `i` to vertex `j`. -/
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

/-- Graph distance on Γ_12, read from the finite table. -/
def icosaDist (i j : V₁₂) : ℕ :=
  (icosaDistFlat[12 * i.val + j.val]?).getD 0

/-- Adjacency on Γ_12. -/
def icosaAdjacent (i j : V₁₂) : Bool :=
  decide (icosaDist i j = 1)

/-! ## Section 2. Sanity checks -/

/-- The diagonal entries are zero. -/
theorem dist_self_zero : ∀ i : V₁₂, icosaDist i i = 0 := by
  native_decide

/-- The table is symmetric. -/
theorem dist_symm : ∀ i j : V₁₂, icosaDist i j = icosaDist j i := by
  native_decide

/-- The diameter is at most 3. -/
theorem dist_le_three : ∀ i j : V₁₂, icosaDist i j ≤ 3 := by
  native_decide

/-- The graph has exactly 30 unordered edges. -/
theorem edge_count_eq_thirty :
    (((vertices ×ˢ vertices).filter
      (fun p => p.1.val < p.2.val ∧ icosaDist p.1 p.2 = 1)).card) = 30 := by
  native_decide

/-- From vertex 0, the distance layer multiplicities are (1,5,5,1). -/
theorem layer_count_from_zero :
    ((vertices.filter (fun j => icosaDist (0 : V₁₂) j = 0)).card = 1) ∧
    ((vertices.filter (fun j => icosaDist (0 : V₁₂) j = 1)).card = 5) ∧
    ((vertices.filter (fun j => icosaDist (0 : V₁₂) j = 2)).card = 5) ∧
    ((vertices.filter (fun j => icosaDist (0 : V₁₂) j = 3)).card = 1) := by
  native_decide

/-! ## Section 3. Distance-bounded cliques and ν_k -/

/-- `S` has all pairwise distances at most `k`. -/
def allPairsLE (k : ℕ) (S : Finset V₁₂) : Bool :=
  decide (∀ x ∈ S, ∀ y ∈ S, x ≠ y → icosaDist x y ≤ k)

/-- There exists an `N`-element subset whose all pairwise distances are at most `k`. -/
def existsBoundedSubset (k N : ℕ) : Bool :=
  decide (0 < ((vertices.powersetCard N).filter
    (fun S => allPairsLE k S = true)).card)

/-- **ν₁(Γ₁₂) = 3**: a triangle exists, but no 4-clique exists. -/
theorem nu_one_eq_three :
    existsBoundedSubset 1 3 = true ∧ existsBoundedSubset 1 4 = false := by
  native_decide

/-- **ν₂(Γ₁₂) = 6**: six vertices can avoid antipodal pairs, seven cannot. -/
theorem nu_two_eq_six :
    existsBoundedSubset 2 6 = true ∧ existsBoundedSubset 2 7 = false := by
  native_decide

/-- **ν₃(Γ₁₂) = 12**: the whole graph has diameter 3. -/
theorem nu_three_eq_twelve :
    existsBoundedSubset 3 12 = true := by
  native_decide

/-! ## Section 4. Frustration-threshold statements -/

/-- Three sources can simultaneously saturate all pairwise nearest-neighbor demands. -/
theorem three_sources_can_all_be_nearest :
    existsBoundedSubset 1 3 = true := by
  native_decide

/-- Four sources cannot simultaneously saturate all pairwise nearest-neighbor demands. -/
theorem four_sources_force_nonnearest_pair :
    existsBoundedSubset 1 4 = false := by
  native_decide

/-- Six sources can still avoid antipodal pairs. -/
theorem six_sources_can_avoid_antipodal_pairs :
    existsBoundedSubset 2 6 = true := by
  native_decide

/-- Seven sources necessarily contain an antipodal pair. -/
theorem seven_sources_force_antipodal_pair :
    existsBoundedSubset 2 7 = false := by
  native_decide

/-! ## Section 5. Explicit frustration indices -/

/-- Unordered pairs inside a finite source set. -/
def unorderedPairs (S : Finset V₁₂) : Finset (V₁₂ × V₁₂) :=
  (S ×ˢ S).filter (fun p => p.1.val < p.2.val)

/-- Number of unordered source pairs at a specified graph distance. -/
def pairCountAtDistance (δ : ℕ) (S : Finset V₁₂) : ℕ :=
  ((unorderedPairs S).filter (fun p => icosaDist p.1 p.2 = δ)).card

/-- Nearest-neighbor frustration index: number of unordered pairs not at distance 1. -/
def nearestFrustrationIndex (S : Finset V₁₂) : ℕ :=
  (unorderedPairs S).card - pairCountAtDistance 1 S

/-- Antipodal frustration index: number of unordered pairs at distance 3. -/
def antipodalFrustrationIndex (S : Finset V₁₂) : ℕ :=
  pairCountAtDistance 3 S

/-- There exists an `N`-source set with nearest-neighbor frustration index `m`. -/
def existsNearestFrustration (N m : ℕ) : Bool :=
  decide (0 < ((vertices.powersetCard N).filter
    (fun S => nearestFrustrationIndex S = m)).card)

/-- There exists an `N`-source set with antipodal frustration index `m`. -/
def existsAntipodalFrustration (N m : ℕ) : Bool :=
  decide (0 < ((vertices.powersetCard N).filter
    (fun S => antipodalFrustrationIndex S = m)).card)

/-- For N=3, nearest-neighbor frustration can be zero. -/
theorem nearest_frustration_three_zero_attainable :
    existsNearestFrustration 3 0 = true := by
  native_decide

/-- For N=4, nearest-neighbor frustration cannot be zero. -/
theorem nearest_frustration_four_zero_impossible :
    existsNearestFrustration 4 0 = false := by
  native_decide

/-- For N=4, nearest-neighbor frustration index 1 is attainable. -/
theorem nearest_frustration_four_one_attainable :
    existsNearestFrustration 4 1 = true := by
  native_decide

/-- For N=6, antipodal frustration can be zero. -/
theorem antipodal_frustration_six_zero_attainable :
    existsAntipodalFrustration 6 0 = true := by
  native_decide

/-- For N=7, antipodal frustration cannot be zero. -/
theorem antipodal_frustration_seven_zero_impossible :
    existsAntipodalFrustration 7 0 = false := by
  native_decide

/-- For N=7, antipodal frustration index 1 is attainable. -/
theorem antipodal_frustration_seven_one_attainable :
    existsAntipodalFrustration 7 1 = true := by
  native_decide

/-! ## Section 6. Realizable ordered distance triples -/

/-- Distinct ordered source triples.  Type is right-associated:
    `V₁₂ × (V₁₂ × V₁₂)`. -/
def distinctTriples : Finset (V₁₂ × V₁₂ × V₁₂) :=
  (vertices ×ˢ (vertices ×ˢ vertices)).filter
    (fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2)

/-- The ordered distance triple `(d_ab, d_bc, d_ca)`. -/
def distanceTriple (p : V₁₂ × V₁₂ × V₁₂) : ℕ × ℕ × ℕ :=
  (icosaDist p.1 p.2.1, icosaDist p.2.1 p.2.2, icosaDist p.2.2 p.1)

/-- Realizable ordered distance triples for distinct source triples. -/
def TGamma : Finset (ℕ × ℕ × ℕ) :=
  distinctTriples.image distanceTriple

/-- Exactly 14 ordered distance triples are realized. -/
theorem TGamma_card_eq_fourteen : TGamma.card = 14 := by
  native_decide

/-- The realizable distance-triple image is a proper subset of `{1,2,3}^3`,
    whose cardinality is 27. -/
theorem TGamma_card_lt_box : TGamma.card < 27 := by
  native_decide

/-! ## Section 7. Summary theorem -/

/--
M-layer summary for the GravityCrossTerm N-body verification case.

The pairwise cross-kernel grammar has finite graph-theoretic thresholds on the
A_5 icosahedral seed:
  * all-nearest saturation is possible for N=3 and impossible for N=4;
  * all-distance-≤2 saturation is possible for N=6 and impossible for N=7;
  * the triple-distance image is constrained: |T_Γ| = 14 < 27.
-/
theorem nbody_frustration_summary :
    (existsBoundedSubset 1 3 = true ∧ existsBoundedSubset 1 4 = false) ∧
    (existsBoundedSubset 2 6 = true ∧ existsBoundedSubset 2 7 = false) ∧
    (existsBoundedSubset 3 12 = true) ∧
    (existsNearestFrustration 3 0 = true ∧
      existsNearestFrustration 4 0 = false ∧
      existsNearestFrustration 4 1 = true) ∧
    (existsAntipodalFrustration 6 0 = true ∧
      existsAntipodalFrustration 7 0 = false ∧
      existsAntipodalFrustration 7 1 = true) ∧
    (TGamma.card = 14 ∧ TGamma.card < 27) := by
  native_decide

/-! ## Section 8. Interpretation tag, not an M-layer theorem -/

/-- Documentary interpretation contract used by the paper:
    the finite thresholds above support the reading that multi-source
    difficulty in the declared static quadratic grammar appears as
    clique-bounded cross-term frustration. -/
def NBodyInterpretationContract : Prop :=
  True

theorem NBodyInterpretationContract_holds : NBodyInterpretationContract := by
  trivial

end IcosaNBodyFrustrationAudit
end A5Cosmology
