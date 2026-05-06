/-
  IcosaGreenFunctionTable.lean

  A₅ cosmology / finite-graph gravity route.

  Purpose:
  Record the M-layer finite table for the Laplacian Green function of the
  seed icosahedral graph Γ₀, grouped by graph-distance layers.

  This file does not construct the pseudo-inverse matrix from first principles.
  It is a small table/audit file whose role is to lock the sign pattern needed
  for the next Attractive Sign Theorem route:

      G₀ > G₁ > G₂ > G₃,
      hence U(r) := -G(r) is lower at shorter off-diagonal distance.

  The crucial correction is that positivity of the Green function is not
  required.  In the icosahedral table the off-diagonal values at distances 2
  and 3 are negative.  What is required for the attractive sign is distance
  ordering:

      G₁ > G₂ > G₃.

  Firewall:
  This file proves only the finite distance-layer sign table and the induced
  sign convention for U = -G.  It does not prove the continuum Newton limit,
  the GR limit, the equivalence principle, Newton's constant, or attraction in
  every A₅ finite medium.
-/

import Mathlib

namespace A5Cosmology
namespace IcosaGreenFunctionTable

/--
Distance layers of the seed icosahedral graph Γ₀.

The graph diameter is 3.  The off-diagonal layers are distance 1, 2, and 3.
-/
inductive IcosaDistanceLayer where
  | self
  | adjacent
  | twoStep
  | antipodal
  deriving DecidableEq, Repr

/-- The graph distance represented by each layer. -/
def layerDistance : IcosaDistanceLayer → Nat
  | .self => 0
  | .adjacent => 1
  | .twoStep => 2
  | .antipodal => 3

/--
Distance-layer Green values for the Laplacian pseudo-inverse of Γ₀.

The relevant off-diagonal ordering is

  `G₁ = 1/90 > G₂ = -7/180 > G₃ = -1/18`.

The diagonal value is included for completeness.
-/
def greenValue : IcosaDistanceLayer → Rat
  | .self => (7 : Rat) / 36
  | .adjacent => (1 : Rat) / 90
  | .twoStep => (-7 : Rat) / 180
  | .antipodal => (-1 : Rat) / 18

/-- Interaction potential induced by the sign convention `U = -G`. -/
def attractivePotentialValue (L : IcosaDistanceLayer) : Rat :=
  - greenValue L

@[simp] theorem layerDistance_self : layerDistance .self = 0 := rfl
@[simp] theorem layerDistance_adjacent : layerDistance .adjacent = 1 := rfl
@[simp] theorem layerDistance_twoStep : layerDistance .twoStep = 2 := rfl
@[simp] theorem layerDistance_antipodal : layerDistance .antipodal = 3 := rfl

@[simp] theorem green_self_eq : greenValue .self = (7 : Rat) / 36 := rfl
@[simp] theorem green_adjacent_eq : greenValue .adjacent = (1 : Rat) / 90 := rfl
@[simp] theorem green_twoStep_eq : greenValue .twoStep = (-7 : Rat) / 180 := rfl
@[simp] theorem green_antipodal_eq : greenValue .antipodal = (-1 : Rat) / 18 := rfl

@[simp] theorem potential_self_eq :
    attractivePotentialValue .self = (-7 : Rat) / 36 := by
  norm_num [attractivePotentialValue, greenValue]

@[simp] theorem potential_adjacent_eq :
    attractivePotentialValue .adjacent = (-1 : Rat) / 90 := by
  norm_num [attractivePotentialValue, greenValue]

@[simp] theorem potential_twoStep_eq :
    attractivePotentialValue .twoStep = (7 : Rat) / 180 := by
  norm_num [attractivePotentialValue, greenValue]

@[simp] theorem potential_antipodal_eq :
    attractivePotentialValue .antipodal = (1 : Rat) / 18 := by
  norm_num [attractivePotentialValue, greenValue]

/-- The diagonal Green value is greater than the distance-1 value. -/
theorem green_self_gt_adjacent :
    greenValue .self > greenValue .adjacent := by
  norm_num [greenValue]

/-- The distance-1 Green value is greater than the distance-2 value. -/
theorem green_adjacent_gt_twoStep :
    greenValue .adjacent > greenValue .twoStep := by
  norm_num [greenValue]

/-- The distance-2 Green value is greater than the distance-3 value. -/
theorem green_twoStep_gt_antipodal :
    greenValue .twoStep > greenValue .antipodal := by
  norm_num [greenValue]

/-- Full distance-layer ordering for the seed icosahedral Green table. -/
theorem green_distance_layer_order :
    greenValue .self > greenValue .adjacent ∧
    greenValue .adjacent > greenValue .twoStep ∧
    greenValue .twoStep > greenValue .antipodal := by
  constructor
  · exact green_self_gt_adjacent
  · constructor
    · exact green_adjacent_gt_twoStep
    · exact green_twoStep_gt_antipodal

/-- The off-diagonal Green function is strictly ordered by graph distance. -/
theorem green_offDiagonal_distance_monotone :
    greenValue .adjacent > greenValue .twoStep ∧
    greenValue .twoStep > greenValue .antipodal := by
  exact ⟨green_adjacent_gt_twoStep, green_twoStep_gt_antipodal⟩

/-- The induced potential is lower at distance 1 than at distance 2. -/
theorem potential_adjacent_lt_twoStep :
    attractivePotentialValue .adjacent < attractivePotentialValue .twoStep := by
  norm_num [attractivePotentialValue, greenValue]

/-- The induced potential is lower at distance 2 than at distance 3. -/
theorem potential_twoStep_lt_antipodal :
    attractivePotentialValue .twoStep < attractivePotentialValue .antipodal := by
  norm_num [attractivePotentialValue, greenValue]

/-- Therefore the induced potential is lower at distance 1 than at distance 3. -/
theorem potential_adjacent_lt_antipodal :
    attractivePotentialValue .adjacent < attractivePotentialValue .antipodal := by
  norm_num [attractivePotentialValue, greenValue]

/--
Core sign table for the attractive-potential reading on Γ₀.

For off-diagonal layers, the closer layer has lower `U = -G` value:

  `U₁ < U₂ < U₃`.
-/
theorem attractive_potential_offDiagonal_order :
    attractivePotentialValue .adjacent < attractivePotentialValue .twoStep ∧
    attractivePotentialValue .twoStep < attractivePotentialValue .antipodal := by
  exact ⟨potential_adjacent_lt_twoStep, potential_twoStep_lt_antipodal⟩

/--
If one reads interaction energy as `U = -G`, the seed graph has the correct
finite sign pattern for attraction between zero-mean monopole sources.

This theorem deliberately says only the table-level sign statement.  The
identification of physical sources with zero-mean monopoles is a later bridge.
-/
theorem seed_icosa_has_attractive_sign_core :
    greenValue .adjacent > greenValue .twoStep ∧
    greenValue .twoStep > greenValue .antipodal ∧
    attractivePotentialValue .adjacent < attractivePotentialValue .twoStep ∧
    attractivePotentialValue .twoStep < attractivePotentialValue .antipodal := by
  constructor
  · exact green_adjacent_gt_twoStep
  · constructor
    · exact green_twoStep_gt_antipodal
    · exact attractive_potential_offDiagonal_order

/-- Claim labels for the Green-function attractive-sign audit. -/
inductive IcosaGreenClaim where
  | greenTableForSeedIcosahedron
  | greenDistanceLayered
  | greenOffDiagonalMonotone
  | attractivePotentialLowerAtShorterDistance
  | zeroMeanMonopoleSourceBridgeNeeded
  | derivesAttractionForEveryFiniteGraph
  | derivesAttractionForEveryA5Medium
  | derivesCycleSectorAttraction
  | derivesNewtonConstant
  | provesContinuumNewtonLimit
  | provesEquivalencePrinciple
  | provesGRLimit
  | provesFullNewtonGravity
  deriving DecidableEq, Repr

/-- Claims allowed by this file. -/
def IsAllowedIcosaGreenClaim : IcosaGreenClaim → Bool
  | .greenTableForSeedIcosahedron => true
  | .greenDistanceLayered => true
  | .greenOffDiagonalMonotone => true
  | .attractivePotentialLowerAtShorterDistance => true
  | .zeroMeanMonopoleSourceBridgeNeeded => true
  | .derivesAttractionForEveryFiniteGraph => false
  | .derivesAttractionForEveryA5Medium => false
  | .derivesCycleSectorAttraction => false
  | .derivesNewtonConstant => false
  | .provesContinuumNewtonLimit => false
  | .provesEquivalencePrinciple => false
  | .provesGRLimit => false
  | .provesFullNewtonGravity => false

/-- Claims explicitly forbidden as proved by this file. -/
def IsForbiddenAsProvedIcosaGreenClaim : IcosaGreenClaim → Bool
  | .greenTableForSeedIcosahedron => false
  | .greenDistanceLayered => false
  | .greenOffDiagonalMonotone => false
  | .attractivePotentialLowerAtShorterDistance => false
  | .zeroMeanMonopoleSourceBridgeNeeded => false
  | .derivesAttractionForEveryFiniteGraph => true
  | .derivesAttractionForEveryA5Medium => true
  | .derivesCycleSectorAttraction => true
  | .derivesNewtonConstant => true
  | .provesContinuumNewtonLimit => true
  | .provesEquivalencePrinciple => true
  | .provesGRLimit => true
  | .provesFullNewtonGravity => true

@[simp] theorem allowed_greenTableForSeedIcosahedron :
    IsAllowedIcosaGreenClaim .greenTableForSeedIcosahedron = true := rfl

@[simp] theorem allowed_greenDistanceLayered :
    IsAllowedIcosaGreenClaim .greenDistanceLayered = true := rfl

@[simp] theorem allowed_greenOffDiagonalMonotone :
    IsAllowedIcosaGreenClaim .greenOffDiagonalMonotone = true := rfl

@[simp] theorem allowed_attractivePotentialLowerAtShorterDistance :
    IsAllowedIcosaGreenClaim .attractivePotentialLowerAtShorterDistance = true := rfl

@[simp] theorem allowed_zeroMeanMonopoleSourceBridgeNeeded :
    IsAllowedIcosaGreenClaim .zeroMeanMonopoleSourceBridgeNeeded = true := rfl

@[simp] theorem not_allowed_derivesAttractionForEveryFiniteGraph :
    IsAllowedIcosaGreenClaim .derivesAttractionForEveryFiniteGraph = false := rfl

@[simp] theorem not_allowed_derivesAttractionForEveryA5Medium :
    IsAllowedIcosaGreenClaim .derivesAttractionForEveryA5Medium = false := rfl

@[simp] theorem not_allowed_derivesCycleSectorAttraction :
    IsAllowedIcosaGreenClaim .derivesCycleSectorAttraction = false := rfl

@[simp] theorem not_allowed_derivesNewtonConstant :
    IsAllowedIcosaGreenClaim .derivesNewtonConstant = false := rfl

@[simp] theorem not_allowed_provesContinuumNewtonLimit :
    IsAllowedIcosaGreenClaim .provesContinuumNewtonLimit = false := rfl

@[simp] theorem not_allowed_provesEquivalencePrinciple :
    IsAllowedIcosaGreenClaim .provesEquivalencePrinciple = false := rfl

@[simp] theorem not_allowed_provesGRLimit :
    IsAllowedIcosaGreenClaim .provesGRLimit = false := rfl

@[simp] theorem not_allowed_provesFullNewtonGravity :
    IsAllowedIcosaGreenClaim .provesFullNewtonGravity = false := rfl

@[simp] theorem forbidden_derivesAttractionForEveryFiniteGraph :
    IsForbiddenAsProvedIcosaGreenClaim .derivesAttractionForEveryFiniteGraph = true := rfl

@[simp] theorem forbidden_derivesAttractionForEveryA5Medium :
    IsForbiddenAsProvedIcosaGreenClaim .derivesAttractionForEveryA5Medium = true := rfl

@[simp] theorem forbidden_derivesCycleSectorAttraction :
    IsForbiddenAsProvedIcosaGreenClaim .derivesCycleSectorAttraction = true := rfl

@[simp] theorem forbidden_derivesNewtonConstant :
    IsForbiddenAsProvedIcosaGreenClaim .derivesNewtonConstant = true := rfl

@[simp] theorem forbidden_provesContinuumNewtonLimit :
    IsForbiddenAsProvedIcosaGreenClaim .provesContinuumNewtonLimit = true := rfl

@[simp] theorem forbidden_provesEquivalencePrinciple :
    IsForbiddenAsProvedIcosaGreenClaim .provesEquivalencePrinciple = true := rfl

@[simp] theorem forbidden_provesGRLimit :
    IsForbiddenAsProvedIcosaGreenClaim .provesGRLimit = true := rfl

@[simp] theorem forbidden_provesFullNewtonGravity :
    IsForbiddenAsProvedIcosaGreenClaim .provesFullNewtonGravity = true := rfl

/-- Main audit theorem: allowed finite sign facts are allowed. -/
theorem icosa_green_function_table_audit_theorem :
    IsAllowedIcosaGreenClaim .greenTableForSeedIcosahedron = true ∧
    IsAllowedIcosaGreenClaim .greenDistanceLayered = true ∧
    IsAllowedIcosaGreenClaim .greenOffDiagonalMonotone = true ∧
    IsAllowedIcosaGreenClaim .attractivePotentialLowerAtShorterDistance = true ∧
    IsAllowedIcosaGreenClaim .zeroMeanMonopoleSourceBridgeNeeded = true := by
  simp [IsAllowedIcosaGreenClaim]

/-- Main firewall theorem: large gravity claims are not proved by this table. -/
theorem icosa_green_function_firewall_theorem :
    IsForbiddenAsProvedIcosaGreenClaim .derivesAttractionForEveryFiniteGraph = true ∧
    IsForbiddenAsProvedIcosaGreenClaim .derivesAttractionForEveryA5Medium = true ∧
    IsForbiddenAsProvedIcosaGreenClaim .derivesCycleSectorAttraction = true ∧
    IsForbiddenAsProvedIcosaGreenClaim .derivesNewtonConstant = true ∧
    IsForbiddenAsProvedIcosaGreenClaim .provesContinuumNewtonLimit = true ∧
    IsForbiddenAsProvedIcosaGreenClaim .provesEquivalencePrinciple = true ∧
    IsForbiddenAsProvedIcosaGreenClaim .provesGRLimit = true ∧
    IsForbiddenAsProvedIcosaGreenClaim .provesFullNewtonGravity = true := by
  simp [IsForbiddenAsProvedIcosaGreenClaim]

end IcosaGreenFunctionTable
end A5Cosmology
