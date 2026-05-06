/-
  IcosaAttractivePotentialAudit.lean

  A₅ cosmology / finite-graph gravity route.

  Purpose:
  Convert the seed icosahedral Green-function table into an explicit
  interaction-potential audit.

  The previous file `IcosaGreenFunctionTable.lean` fixes the M-layer table

      G₁ =  1/90,
      G₂ = -7/180,
      G₃ = -1/18,

  and proves the off-diagonal ordering

      G₁ > G₂ > G₃.

  This file records the next sign step:

      U(r) := -G(r),

  so that the potential is lower at shorter off-diagonal graph distance:

      U₁ < U₂ < U₃.

  Scope:
  This is still a finite seed-graph sign audit.  It does not identify all
  physical sources with zero-mean monopoles, does not prove attraction in every
  A₅ medium, and does not prove a continuum Newton or GR limit.
-/

import GravityCrossTerm.IcosaGreenFunctionTable

namespace A5Cosmology
namespace IcosaAttractivePotentialAudit

open IcosaGreenFunctionTable

/--
A movement between two off-diagonal distance layers is energy-lowering if the
arrival layer has lower interaction potential than the departure layer.

The intended reading is `from` = farther layer and `to` = closer layer.
-/
def IsEnergyLoweringMove (src dst : IcosaDistanceLayer) : Prop :=
  attractivePotentialValue dst < attractivePotentialValue src

/-- A purely graph-distance comparison between two distance layers. -/
def IsStrictlyCloserLayer (near far : IcosaDistanceLayer) : Prop :=
  layerDistance near < layerDistance far

/-- Distance layer 1 is closer than distance layer 2. -/
theorem adjacent_closer_than_twoStep :
    IsStrictlyCloserLayer .adjacent .twoStep := by
  norm_num [IsStrictlyCloserLayer, layerDistance]

/-- Distance layer 2 is closer than distance layer 3. -/
theorem twoStep_closer_than_antipodal :
    IsStrictlyCloserLayer .twoStep .antipodal := by
  norm_num [IsStrictlyCloserLayer, layerDistance]

/-- Distance layer 1 is closer than distance layer 3. -/
theorem adjacent_closer_than_antipodal :
    IsStrictlyCloserLayer .adjacent .antipodal := by
  norm_num [IsStrictlyCloserLayer, layerDistance]

/-- Moving from distance layer 2 to distance layer 1 lowers `U = -G`. -/
theorem move_twoStep_to_adjacent_lowers_potential :
    IsEnergyLoweringMove .twoStep .adjacent := by
  exact potential_adjacent_lt_twoStep

/-- Moving from distance layer 3 to distance layer 2 lowers `U = -G`. -/
theorem move_antipodal_to_twoStep_lowers_potential :
    IsEnergyLoweringMove .antipodal .twoStep := by
  exact potential_twoStep_lt_antipodal

/-- Moving from distance layer 3 directly to distance layer 1 lowers `U = -G`. -/
theorem move_antipodal_to_adjacent_lowers_potential :
    IsEnergyLoweringMove .antipodal .adjacent := by
  exact potential_adjacent_lt_antipodal

/--
The finite seed graph has the potential ordering required for an attractive
sign reading: closer off-diagonal layers have lower potential.
-/
theorem closer_offDiagonal_layers_have_lower_potential :
    IsStrictlyCloserLayer .adjacent .twoStep ∧
    IsEnergyLoweringMove .twoStep .adjacent ∧
    IsStrictlyCloserLayer .twoStep .antipodal ∧
    IsEnergyLoweringMove .antipodal .twoStep ∧
    IsStrictlyCloserLayer .adjacent .antipodal ∧
    IsEnergyLoweringMove .antipodal .adjacent := by
  constructor
  · exact adjacent_closer_than_twoStep
  · constructor
    · exact move_twoStep_to_adjacent_lowers_potential
    · constructor
      · exact twoStep_closer_than_antipodal
      · constructor
        · exact move_antipodal_to_twoStep_lowers_potential
        · constructor
          · exact adjacent_closer_than_antipodal
          · exact move_antipodal_to_adjacent_lowers_potential

/--
The imported Green table entails the potential audit used here.

This theorem packages the two readings together:
`G₁ > G₂ > G₃` and therefore `U₁ < U₂ < U₃`.
-/
theorem green_table_implies_attractive_potential_order :
    greenValue .adjacent > greenValue .twoStep ∧
    greenValue .twoStep > greenValue .antipodal ∧
    attractivePotentialValue .adjacent < attractivePotentialValue .twoStep ∧
    attractivePotentialValue .twoStep < attractivePotentialValue .antipodal := by
  exact seed_icosa_has_attractive_sign_core

/--
Claim labels for the seed icosahedral attractive-potential audit.
-/
inductive IcosaAttractivePotentialClaim where
  | importsSeedGreenTable
  | readsInteractionPotentialAsMinusGreen
  | provesCloserOffDiagonalLayerHasLowerPotential
  | provesEnergyLoweringDirectionOnSeedGraph
  | requiresZeroMeanMonopoleSourceBridge
  | requiresPhysicalMotionBridge
  | provesPhysicalMotionFromMathAlone
  | provesAttractionForEveryFiniteGraph
  | provesAttractionForEveryA5Medium
  | provesCycleSectorAttraction
  | derivesNewtonConstant
  | provesContinuumNewtonLimit
  | provesEquivalencePrinciple
  | provesGRLimit
  | provesFullNewtonGravity
  deriving DecidableEq, Repr

/-- Claims allowed by this audit file. -/
def IsAllowedIcosaAttractivePotentialClaim : IcosaAttractivePotentialClaim → Bool
  | .importsSeedGreenTable => true
  | .readsInteractionPotentialAsMinusGreen => true
  | .provesCloserOffDiagonalLayerHasLowerPotential => true
  | .provesEnergyLoweringDirectionOnSeedGraph => true
  | .requiresZeroMeanMonopoleSourceBridge => true
  | .requiresPhysicalMotionBridge => true
  | .provesPhysicalMotionFromMathAlone => false
  | .provesAttractionForEveryFiniteGraph => false
  | .provesAttractionForEveryA5Medium => false
  | .provesCycleSectorAttraction => false
  | .derivesNewtonConstant => false
  | .provesContinuumNewtonLimit => false
  | .provesEquivalencePrinciple => false
  | .provesGRLimit => false
  | .provesFullNewtonGravity => false

/-- Claims forbidden as being proved by this audit file. -/
def IsForbiddenAsProvedIcosaAttractivePotentialClaim : IcosaAttractivePotentialClaim → Bool
  | .importsSeedGreenTable => false
  | .readsInteractionPotentialAsMinusGreen => false
  | .provesCloserOffDiagonalLayerHasLowerPotential => false
  | .provesEnergyLoweringDirectionOnSeedGraph => false
  | .requiresZeroMeanMonopoleSourceBridge => false
  | .requiresPhysicalMotionBridge => false
  | .provesPhysicalMotionFromMathAlone => true
  | .provesAttractionForEveryFiniteGraph => true
  | .provesAttractionForEveryA5Medium => true
  | .provesCycleSectorAttraction => true
  | .derivesNewtonConstant => true
  | .provesContinuumNewtonLimit => true
  | .provesEquivalencePrinciple => true
  | .provesGRLimit => true
  | .provesFullNewtonGravity => true

@[simp] theorem allowed_importsSeedGreenTable :
    IsAllowedIcosaAttractivePotentialClaim .importsSeedGreenTable = true := rfl

@[simp] theorem allowed_readsInteractionPotentialAsMinusGreen :
    IsAllowedIcosaAttractivePotentialClaim .readsInteractionPotentialAsMinusGreen = true := rfl

@[simp] theorem allowed_provesCloserOffDiagonalLayerHasLowerPotential :
    IsAllowedIcosaAttractivePotentialClaim .provesCloserOffDiagonalLayerHasLowerPotential = true := rfl

@[simp] theorem allowed_provesEnergyLoweringDirectionOnSeedGraph :
    IsAllowedIcosaAttractivePotentialClaim .provesEnergyLoweringDirectionOnSeedGraph = true := rfl

@[simp] theorem allowed_requiresZeroMeanMonopoleSourceBridge :
    IsAllowedIcosaAttractivePotentialClaim .requiresZeroMeanMonopoleSourceBridge = true := rfl

@[simp] theorem allowed_requiresPhysicalMotionBridge :
    IsAllowedIcosaAttractivePotentialClaim .requiresPhysicalMotionBridge = true := rfl

@[simp] theorem not_allowed_provesPhysicalMotionFromMathAlone :
    IsAllowedIcosaAttractivePotentialClaim .provesPhysicalMotionFromMathAlone = false := rfl

@[simp] theorem not_allowed_provesAttractionForEveryFiniteGraph :
    IsAllowedIcosaAttractivePotentialClaim .provesAttractionForEveryFiniteGraph = false := rfl

@[simp] theorem not_allowed_provesAttractionForEveryA5Medium :
    IsAllowedIcosaAttractivePotentialClaim .provesAttractionForEveryA5Medium = false := rfl

@[simp] theorem not_allowed_provesCycleSectorAttraction :
    IsAllowedIcosaAttractivePotentialClaim .provesCycleSectorAttraction = false := rfl

@[simp] theorem not_allowed_derivesNewtonConstant :
    IsAllowedIcosaAttractivePotentialClaim .derivesNewtonConstant = false := rfl

@[simp] theorem not_allowed_provesContinuumNewtonLimit :
    IsAllowedIcosaAttractivePotentialClaim .provesContinuumNewtonLimit = false := rfl

@[simp] theorem not_allowed_provesEquivalencePrinciple :
    IsAllowedIcosaAttractivePotentialClaim .provesEquivalencePrinciple = false := rfl

@[simp] theorem not_allowed_provesGRLimit :
    IsAllowedIcosaAttractivePotentialClaim .provesGRLimit = false := rfl

@[simp] theorem not_allowed_provesFullNewtonGravity :
    IsAllowedIcosaAttractivePotentialClaim .provesFullNewtonGravity = false := rfl

@[simp] theorem forbidden_provesPhysicalMotionFromMathAlone :
    IsForbiddenAsProvedIcosaAttractivePotentialClaim .provesPhysicalMotionFromMathAlone = true := rfl

@[simp] theorem forbidden_provesAttractionForEveryFiniteGraph :
    IsForbiddenAsProvedIcosaAttractivePotentialClaim .provesAttractionForEveryFiniteGraph = true := rfl

@[simp] theorem forbidden_provesAttractionForEveryA5Medium :
    IsForbiddenAsProvedIcosaAttractivePotentialClaim .provesAttractionForEveryA5Medium = true := rfl

@[simp] theorem forbidden_provesCycleSectorAttraction :
    IsForbiddenAsProvedIcosaAttractivePotentialClaim .provesCycleSectorAttraction = true := rfl

@[simp] theorem forbidden_derivesNewtonConstant :
    IsForbiddenAsProvedIcosaAttractivePotentialClaim .derivesNewtonConstant = true := rfl

@[simp] theorem forbidden_provesContinuumNewtonLimit :
    IsForbiddenAsProvedIcosaAttractivePotentialClaim .provesContinuumNewtonLimit = true := rfl

@[simp] theorem forbidden_provesEquivalencePrinciple :
    IsForbiddenAsProvedIcosaAttractivePotentialClaim .provesEquivalencePrinciple = true := rfl

@[simp] theorem forbidden_provesGRLimit :
    IsForbiddenAsProvedIcosaAttractivePotentialClaim .provesGRLimit = true := rfl

@[simp] theorem forbidden_provesFullNewtonGravity :
    IsForbiddenAsProvedIcosaAttractivePotentialClaim .provesFullNewtonGravity = true := rfl

/-- Main audit theorem: the seed-graph potential-sign claims are allowed. -/
theorem icosa_attractive_potential_audit_theorem :
    IsAllowedIcosaAttractivePotentialClaim .importsSeedGreenTable = true ∧
    IsAllowedIcosaAttractivePotentialClaim .readsInteractionPotentialAsMinusGreen = true ∧
    IsAllowedIcosaAttractivePotentialClaim .provesCloserOffDiagonalLayerHasLowerPotential = true ∧
    IsAllowedIcosaAttractivePotentialClaim .provesEnergyLoweringDirectionOnSeedGraph = true ∧
    IsAllowedIcosaAttractivePotentialClaim .requiresZeroMeanMonopoleSourceBridge = true ∧
    IsAllowedIcosaAttractivePotentialClaim .requiresPhysicalMotionBridge = true := by
  simp [IsAllowedIcosaAttractivePotentialClaim]

/-- Main firewall theorem: the seed-graph potential audit is not full gravity. -/
theorem icosa_attractive_potential_firewall_theorem :
    IsForbiddenAsProvedIcosaAttractivePotentialClaim .provesPhysicalMotionFromMathAlone = true ∧
    IsForbiddenAsProvedIcosaAttractivePotentialClaim .provesAttractionForEveryFiniteGraph = true ∧
    IsForbiddenAsProvedIcosaAttractivePotentialClaim .provesAttractionForEveryA5Medium = true ∧
    IsForbiddenAsProvedIcosaAttractivePotentialClaim .provesCycleSectorAttraction = true ∧
    IsForbiddenAsProvedIcosaAttractivePotentialClaim .derivesNewtonConstant = true ∧
    IsForbiddenAsProvedIcosaAttractivePotentialClaim .provesContinuumNewtonLimit = true ∧
    IsForbiddenAsProvedIcosaAttractivePotentialClaim .provesEquivalencePrinciple = true ∧
    IsForbiddenAsProvedIcosaAttractivePotentialClaim .provesGRLimit = true ∧
    IsForbiddenAsProvedIcosaAttractivePotentialClaim .provesFullNewtonGravity = true := by
  simp [IsForbiddenAsProvedIcosaAttractivePotentialClaim]

end IcosaAttractivePotentialAudit
end A5Cosmology
