/-
  AttractiveSignTheoremIcosa.lean

  A₅ cosmology / finite-graph gravity route.

  Purpose:
  Package the seed icosahedral Green-function table and the induced
  potential reading into the first explicit finite-graph attractive-sign
  theorem.

  Previous files:

    * `IcosaGreenFunctionTable.lean` fixes the distance-layer Green values

          G₁ =  1/90,
          G₂ = -7/180,
          G₃ = -1/18,

      and proves `G₁ > G₂ > G₃`.

    * `IcosaAttractivePotentialAudit.lean` reads

          U(r) := -G(r)

      and proves `U₁ < U₂ < U₃`.

  This file introduces a deliberately small formal wrapper:

    * a `SeedZeroMeanMonopolePair` is a pair of zero-mean monopole sources
      represented only by its off-diagonal distance layer;
    * its equilibrium interaction energy is the finite table value `U=-G`;
    * moving the pair from a farther off-diagonal layer to a closer one lowers
      the equilibrium interaction energy.

  Scope:
  This is an M-layer sign theorem for the seed icosahedral distance table.
  It does not construct the pseudo-inverse matrix, does not identify all
  physical sources with zero-mean monopoles, does not prove attraction in every
  A₅ medium, and does not prove Newton's constant, a continuum Newton limit, an
  equivalence principle, a GR limit, or full Newtonian gravity.
-/

import GravityCrossTerm.IcosaAttractivePotentialAudit

namespace A5Cosmology
namespace AttractiveSignTheoremIcosa

open IcosaGreenFunctionTable
open IcosaAttractivePotentialAudit

/--
A seed zero-mean monopole pair, compressed to its off-diagonal distance layer.

The word "zero-mean" records the finite-graph Poisson convention: on a closed
finite graph the constant mode is removed before using the Laplacian Green
function.  This structure does not yet construct the vertex-level source
vector; it records only the off-diagonal layer needed for the sign theorem.
-/
structure SeedZeroMeanMonopolePair where
  layer : IcosaDistanceLayer
  offDiagonal : layer ≠ .self

/-- Canonical pair at graph distance 1. -/
def adjacentPair : SeedZeroMeanMonopolePair where
  layer := .adjacent
  offDiagonal := by
    intro h
    cases h

/-- Canonical pair at graph distance 2. -/
def twoStepPair : SeedZeroMeanMonopolePair where
  layer := .twoStep
  offDiagonal := by
    intro h
    cases h

/-- Canonical pair at graph distance 3, the antipodal layer. -/
def antipodalPair : SeedZeroMeanMonopolePair where
  layer := .antipodal
  offDiagonal := by
    intro h
    cases h

/--
Equilibrium interaction energy of a zero-mean monopole pair on the seed graph.

This is the table-level specialization of the relaxed energy cross term

  `E_eq(a,b) = -G(dist(a,b))`,

with all universal positive scale factors suppressed.
-/
def equilibriumInteractionEnergy (p : SeedZeroMeanMonopolePair) : Rat :=
  attractivePotentialValue p.layer

@[simp] theorem adjacentPair_layer : adjacentPair.layer = .adjacent := rfl
@[simp] theorem twoStepPair_layer : twoStepPair.layer = .twoStep := rfl
@[simp] theorem antipodalPair_layer : antipodalPair.layer = .antipodal := rfl

@[simp] theorem adjacentPair_energy :
    equilibriumInteractionEnergy adjacentPair = attractivePotentialValue .adjacent := rfl

@[simp] theorem twoStepPair_energy :
    equilibriumInteractionEnergy twoStepPair = attractivePotentialValue .twoStep := rfl

@[simp] theorem antipodalPair_energy :
    equilibriumInteractionEnergy antipodalPair = attractivePotentialValue .antipodal := rfl

/-- A pair `near` is strictly closer than a pair `far` if its layer distance is smaller. -/
def PairStrictlyCloser (near far : SeedZeroMeanMonopolePair) : Prop :=
  layerDistance near.layer < layerDistance far.layer

/-- Moving from `far` to `near` is attractive-sign energy lowering. -/
def AttractiveEnergyLoweringMove (far near : SeedZeroMeanMonopolePair) : Prop :=
  PairStrictlyCloser near far ∧
  equilibriumInteractionEnergy near < equilibriumInteractionEnergy far

/-- Distance-1 pair is closer than distance-2 pair. -/
theorem adjacentPair_closer_than_twoStepPair :
    PairStrictlyCloser adjacentPair twoStepPair := by
  norm_num [PairStrictlyCloser, layerDistance]

/-- Distance-2 pair is closer than distance-3 pair. -/
theorem twoStepPair_closer_than_antipodalPair :
    PairStrictlyCloser twoStepPair antipodalPair := by
  norm_num [PairStrictlyCloser, layerDistance]

/-- Distance-1 pair is closer than distance-3 pair. -/
theorem adjacentPair_closer_than_antipodalPair :
    PairStrictlyCloser adjacentPair antipodalPair := by
  norm_num [PairStrictlyCloser, layerDistance]

/-- Moving a zero-mean monopole pair from distance 2 to distance 1 lowers energy. -/
theorem attractive_move_twoStep_to_adjacent :
    AttractiveEnergyLoweringMove twoStepPair adjacentPair := by
  constructor
  · exact adjacentPair_closer_than_twoStepPair
  · simpa [equilibriumInteractionEnergy] using potential_adjacent_lt_twoStep

/-- Moving a zero-mean monopole pair from distance 3 to distance 2 lowers energy. -/
theorem attractive_move_antipodal_to_twoStep :
    AttractiveEnergyLoweringMove antipodalPair twoStepPair := by
  constructor
  · exact twoStepPair_closer_than_antipodalPair
  · simpa [equilibriumInteractionEnergy] using potential_twoStep_lt_antipodal

/-- Moving a zero-mean monopole pair from distance 3 to distance 1 lowers energy. -/
theorem attractive_move_antipodal_to_adjacent :
    AttractiveEnergyLoweringMove antipodalPair adjacentPair := by
  constructor
  · exact adjacentPair_closer_than_antipodalPair
  · simpa [equilibriumInteractionEnergy] using potential_adjacent_lt_antipodal

/--
Seed icosahedral Attractive Sign Theorem.

For the off-diagonal distance layers of Γ₀, every elementary move from a farther
layer to a closer layer lowers the relaxed interaction energy `E_eq = -G` for
zero-mean monopole pairs.
-/
theorem attractive_sign_theorem_seed_icosa :
    AttractiveEnergyLoweringMove twoStepPair adjacentPair ∧
    AttractiveEnergyLoweringMove antipodalPair twoStepPair ∧
    AttractiveEnergyLoweringMove antipodalPair adjacentPair := by
  exact ⟨attractive_move_twoStep_to_adjacent,
    attractive_move_antipodal_to_twoStep,
    attractive_move_antipodal_to_adjacent⟩

/--
Connection theorem to the previous potential audit.

The theorem states that the previous finite potential audit is exactly strong
enough to support the seed zero-mean-monopole attractive sign theorem.
-/
theorem potential_audit_supports_seed_attractive_sign :
    IsEnergyLoweringMove .twoStep .adjacent ∧
    IsEnergyLoweringMove .antipodal .twoStep ∧
    IsEnergyLoweringMove .antipodal .adjacent ∧
    AttractiveEnergyLoweringMove twoStepPair adjacentPair ∧
    AttractiveEnergyLoweringMove antipodalPair twoStepPair ∧
    AttractiveEnergyLoweringMove antipodalPair adjacentPair := by
  exact ⟨move_twoStep_to_adjacent_lowers_potential,
    move_antipodal_to_twoStep_lowers_potential,
    move_antipodal_to_adjacent_lowers_potential,
    attractive_move_twoStep_to_adjacent,
    attractive_move_antipodal_to_twoStep,
    attractive_move_antipodal_to_adjacent⟩

/-- Claim labels for the seed attractive-sign theorem. -/
inductive AttractiveSignIcosaClaim where
  | definesSeedZeroMeanMonopolePair
  | usesRelaxedEnergyAsMinusGreen
  | provesDistanceTwoToOneEnergyLowering
  | provesDistanceThreeToTwoEnergyLowering
  | provesSeedIcosaAttractiveSign
  | requiresPhysicalSourceIdentificationBridge
  | requiresPhysicalMotionBridge
  | constructsPseudoInverseMatrix
  | provesAllA5MediaAttractive
  | provesEveryFiniteGraphAttractive
  | provesCycleSectorAttractive
  | derivesNewtonConstant
  | provesContinuumNewtonLimit
  | provesEquivalencePrinciple
  | provesGRLimit
  | provesFullNewtonGravity
  deriving DecidableEq, Repr

/-- Claims allowed by this seed attractive-sign theorem. -/
def IsAllowedAttractiveSignIcosaClaim : AttractiveSignIcosaClaim → Bool
  | .definesSeedZeroMeanMonopolePair => true
  | .usesRelaxedEnergyAsMinusGreen => true
  | .provesDistanceTwoToOneEnergyLowering => true
  | .provesDistanceThreeToTwoEnergyLowering => true
  | .provesSeedIcosaAttractiveSign => true
  | .requiresPhysicalSourceIdentificationBridge => true
  | .requiresPhysicalMotionBridge => true
  | .constructsPseudoInverseMatrix => false
  | .provesAllA5MediaAttractive => false
  | .provesEveryFiniteGraphAttractive => false
  | .provesCycleSectorAttractive => false
  | .derivesNewtonConstant => false
  | .provesContinuumNewtonLimit => false
  | .provesEquivalencePrinciple => false
  | .provesGRLimit => false
  | .provesFullNewtonGravity => false

/-- Claims forbidden as being proved by this file. -/
def IsForbiddenAsProvedAttractiveSignIcosaClaim : AttractiveSignIcosaClaim → Bool
  | .definesSeedZeroMeanMonopolePair => false
  | .usesRelaxedEnergyAsMinusGreen => false
  | .provesDistanceTwoToOneEnergyLowering => false
  | .provesDistanceThreeToTwoEnergyLowering => false
  | .provesSeedIcosaAttractiveSign => false
  | .requiresPhysicalSourceIdentificationBridge => false
  | .requiresPhysicalMotionBridge => false
  | .constructsPseudoInverseMatrix => true
  | .provesAllA5MediaAttractive => true
  | .provesEveryFiniteGraphAttractive => true
  | .provesCycleSectorAttractive => true
  | .derivesNewtonConstant => true
  | .provesContinuumNewtonLimit => true
  | .provesEquivalencePrinciple => true
  | .provesGRLimit => true
  | .provesFullNewtonGravity => true

@[simp] theorem allowed_definesSeedZeroMeanMonopolePair :
    IsAllowedAttractiveSignIcosaClaim .definesSeedZeroMeanMonopolePair = true := rfl

@[simp] theorem allowed_usesRelaxedEnergyAsMinusGreen :
    IsAllowedAttractiveSignIcosaClaim .usesRelaxedEnergyAsMinusGreen = true := rfl

@[simp] theorem allowed_provesDistanceTwoToOneEnergyLowering :
    IsAllowedAttractiveSignIcosaClaim .provesDistanceTwoToOneEnergyLowering = true := rfl

@[simp] theorem allowed_provesDistanceThreeToTwoEnergyLowering :
    IsAllowedAttractiveSignIcosaClaim .provesDistanceThreeToTwoEnergyLowering = true := rfl

@[simp] theorem allowed_provesSeedIcosaAttractiveSign :
    IsAllowedAttractiveSignIcosaClaim .provesSeedIcosaAttractiveSign = true := rfl

@[simp] theorem allowed_requiresPhysicalSourceIdentificationBridge :
    IsAllowedAttractiveSignIcosaClaim .requiresPhysicalSourceIdentificationBridge = true := rfl

@[simp] theorem allowed_requiresPhysicalMotionBridge :
    IsAllowedAttractiveSignIcosaClaim .requiresPhysicalMotionBridge = true := rfl

@[simp] theorem not_allowed_constructsPseudoInverseMatrix :
    IsAllowedAttractiveSignIcosaClaim .constructsPseudoInverseMatrix = false := rfl

@[simp] theorem not_allowed_provesAllA5MediaAttractive :
    IsAllowedAttractiveSignIcosaClaim .provesAllA5MediaAttractive = false := rfl

@[simp] theorem not_allowed_provesEveryFiniteGraphAttractive :
    IsAllowedAttractiveSignIcosaClaim .provesEveryFiniteGraphAttractive = false := rfl

@[simp] theorem not_allowed_provesCycleSectorAttractive :
    IsAllowedAttractiveSignIcosaClaim .provesCycleSectorAttractive = false := rfl

@[simp] theorem not_allowed_derivesNewtonConstant :
    IsAllowedAttractiveSignIcosaClaim .derivesNewtonConstant = false := rfl

@[simp] theorem not_allowed_provesContinuumNewtonLimit :
    IsAllowedAttractiveSignIcosaClaim .provesContinuumNewtonLimit = false := rfl

@[simp] theorem not_allowed_provesEquivalencePrinciple :
    IsAllowedAttractiveSignIcosaClaim .provesEquivalencePrinciple = false := rfl

@[simp] theorem not_allowed_provesGRLimit :
    IsAllowedAttractiveSignIcosaClaim .provesGRLimit = false := rfl

@[simp] theorem not_allowed_provesFullNewtonGravity :
    IsAllowedAttractiveSignIcosaClaim .provesFullNewtonGravity = false := rfl

@[simp] theorem forbidden_constructsPseudoInverseMatrix :
    IsForbiddenAsProvedAttractiveSignIcosaClaim .constructsPseudoInverseMatrix = true := rfl

@[simp] theorem forbidden_provesAllA5MediaAttractive :
    IsForbiddenAsProvedAttractiveSignIcosaClaim .provesAllA5MediaAttractive = true := rfl

@[simp] theorem forbidden_provesEveryFiniteGraphAttractive :
    IsForbiddenAsProvedAttractiveSignIcosaClaim .provesEveryFiniteGraphAttractive = true := rfl

@[simp] theorem forbidden_provesCycleSectorAttractive :
    IsForbiddenAsProvedAttractiveSignIcosaClaim .provesCycleSectorAttractive = true := rfl

@[simp] theorem forbidden_derivesNewtonConstant :
    IsForbiddenAsProvedAttractiveSignIcosaClaim .derivesNewtonConstant = true := rfl

@[simp] theorem forbidden_provesContinuumNewtonLimit :
    IsForbiddenAsProvedAttractiveSignIcosaClaim .provesContinuumNewtonLimit = true := rfl

@[simp] theorem forbidden_provesEquivalencePrinciple :
    IsForbiddenAsProvedAttractiveSignIcosaClaim .provesEquivalencePrinciple = true := rfl

@[simp] theorem forbidden_provesGRLimit :
    IsForbiddenAsProvedAttractiveSignIcosaClaim .provesGRLimit = true := rfl

@[simp] theorem forbidden_provesFullNewtonGravity :
    IsForbiddenAsProvedAttractiveSignIcosaClaim .provesFullNewtonGravity = true := rfl

/-- Main audit theorem: the seed attractive-sign claims are allowed. -/
theorem attractive_sign_icosa_audit_theorem :
    IsAllowedAttractiveSignIcosaClaim .definesSeedZeroMeanMonopolePair = true ∧
    IsAllowedAttractiveSignIcosaClaim .usesRelaxedEnergyAsMinusGreen = true ∧
    IsAllowedAttractiveSignIcosaClaim .provesDistanceTwoToOneEnergyLowering = true ∧
    IsAllowedAttractiveSignIcosaClaim .provesDistanceThreeToTwoEnergyLowering = true ∧
    IsAllowedAttractiveSignIcosaClaim .provesSeedIcosaAttractiveSign = true ∧
    IsAllowedAttractiveSignIcosaClaim .requiresPhysicalSourceIdentificationBridge = true ∧
    IsAllowedAttractiveSignIcosaClaim .requiresPhysicalMotionBridge = true := by
  simp [IsAllowedAttractiveSignIcosaClaim]

/-- Main firewall theorem: the seed attractive-sign theorem is not full gravity. -/
theorem attractive_sign_icosa_firewall_theorem :
    IsForbiddenAsProvedAttractiveSignIcosaClaim .constructsPseudoInverseMatrix = true ∧
    IsForbiddenAsProvedAttractiveSignIcosaClaim .provesAllA5MediaAttractive = true ∧
    IsForbiddenAsProvedAttractiveSignIcosaClaim .provesEveryFiniteGraphAttractive = true ∧
    IsForbiddenAsProvedAttractiveSignIcosaClaim .provesCycleSectorAttractive = true ∧
    IsForbiddenAsProvedAttractiveSignIcosaClaim .derivesNewtonConstant = true ∧
    IsForbiddenAsProvedAttractiveSignIcosaClaim .provesContinuumNewtonLimit = true ∧
    IsForbiddenAsProvedAttractiveSignIcosaClaim .provesEquivalencePrinciple = true ∧
    IsForbiddenAsProvedAttractiveSignIcosaClaim .provesGRLimit = true ∧
    IsForbiddenAsProvedAttractiveSignIcosaClaim .provesFullNewtonGravity = true := by
  simp [IsForbiddenAsProvedAttractiveSignIcosaClaim]

end AttractiveSignTheoremIcosa
end A5Cosmology
