/-
  ZeroMeanMonopoleSource.lean

  A₅ cosmology / finite-graph gravity route.

  Purpose:
  Add the source-side M-layer convention needed for the attractive-sign route.

  On a closed finite graph the graph Laplacian has the constant vector in its
  kernel.  Therefore a point source must be used in its zero-mode removed form

      ρ₀ = δ₀ - (1/|V|)·1,

  and for the seed icosahedral graph |V| = 12.

  `IcosaLaplacianMatrix.lean` already records the radial source profile

      δ₀ - (1/12)·1 = (11/12, -1/12, -1/12, -1/12)

  and proves that it has weighted sum zero and that the seed Green table solves
  the reduced Poisson equation.  This file packages that convention as a
  zero-mean monopole source and records the key source-side identity:

      (δ_b - (1/12)·1)^T G_a = G(d(a,b)),

  in distance-layer form, because the Green column has zero weighted mean.

  Consequently the interaction-energy reading

      E_int(a,b) = -G(d(a,b))

  is compatible with the zero-mean source convention used on a closed finite
  graph.

  Scope:
  This file does not construct vertex-level source vectors for all vertices,
  does not construct a full Moore--Penrose pseudo-inverse matrix, and does not
  prove attraction in arbitrary finite graphs or arbitrary A₅ media.  It fixes
  the source-side convention required by the seed attractive-sign theorem.
-/

import GravityCrossTerm.IcosaLaplacianMatrix

namespace A5Cosmology
namespace ZeroMeanMonopoleSource

open IcosaGreenFunctionTable
open IcosaLaplacianMatrix

/-- A radial source profile on the seed icosahedral graph. -/
abbrev SourceProfile := RadialProfile

/-- A radial source profile whose total charge vanishes. -/
structure SeedZeroMeanSource where
  profile : SourceProfile
  zeroMean : weightedLayerSum profile = 0

/-- The uniform background value subtracted from a point source on Γ₀. -/
def seedUniformBackground : Rat := (1 : Rat) / seedVertexCount

/-- The zero-mean monopole source at a base vertex, compressed to distance layers. -/
def baseZeroMeanMonopoleProfile : SourceProfile :=
  zeroMeanPointSourceAtBase

/-- The base zero-mean monopole packaged with its zero-sum proof. -/
def baseZeroMeanMonopole : SeedZeroMeanSource where
  profile := baseZeroMeanMonopoleProfile
  zeroMean := by
    simpa [baseZeroMeanMonopoleProfile] using
      zeroMeanPointSourceAtBase_weighted_sum_zero

@[simp] theorem seedUniformBackground_eq :
    seedUniformBackground = (1 : Rat) / 12 := by
  norm_num [seedUniformBackground, seedVertexCount]

@[simp] theorem baseZeroMeanMonopoleProfile_self :
    baseZeroMeanMonopoleProfile .self = (11 : Rat) / 12 := rfl

@[simp] theorem baseZeroMeanMonopoleProfile_adjacent :
    baseZeroMeanMonopoleProfile .adjacent = (-1 : Rat) / 12 := rfl

@[simp] theorem baseZeroMeanMonopoleProfile_twoStep :
    baseZeroMeanMonopoleProfile .twoStep = (-1 : Rat) / 12 := rfl

@[simp] theorem baseZeroMeanMonopoleProfile_antipodal :
    baseZeroMeanMonopoleProfile .antipodal = (-1 : Rat) / 12 := rfl

/-- The zero-mean monopole source has total charge zero. -/
theorem baseZeroMeanMonopoleProfile_weighted_sum_zero :
    weightedLayerSum baseZeroMeanMonopoleProfile = 0 := by
  simpa [baseZeroMeanMonopoleProfile] using
    zeroMeanPointSourceAtBase_weighted_sum_zero

/-- The packaged base monopole really has the expected radial profile. -/
theorem baseZeroMeanMonopole_profile_eq :
    baseZeroMeanMonopole.profile = baseZeroMeanMonopoleProfile := rfl

/-- The packaged base monopole has zero total charge. -/
theorem baseZeroMeanMonopole_zeroMean :
    weightedLayerSum baseZeroMeanMonopole.profile = 0 := by
  exact baseZeroMeanMonopole.zeroMean

/--
Pair a zero-mean point source at an off-diagonal layer with the Green column
centered at the base vertex.

The subtraction of the uniform background contributes the weighted mean of the
Green column, which is zero for the seed Green profile.
-/
def zeroMeanPairingWithBaseGreen (L : IcosaDistanceLayer) : Rat :=
  greenValue L - seedUniformBackground * weightedLayerSum seedGreenProfile

/-- The zero-mean source pairing reduces to the Green value itself. -/
theorem zeroMeanPairingWithBaseGreen_eq_greenValue (L : IcosaDistanceLayer) :
    zeroMeanPairingWithBaseGreen L = greenValue L := by
  unfold zeroMeanPairingWithBaseGreen
  rw [seedGreenProfile_weighted_sum_zero]
  norm_num [seedUniformBackground, seedVertexCount]

/-- The adjacent-layer zero-mean source pairing. -/
theorem zeroMeanPairing_adjacent :
    zeroMeanPairingWithBaseGreen .adjacent = (1 : Rat) / 90 := by
  rw [zeroMeanPairingWithBaseGreen_eq_greenValue]
  rfl

/-- The distance-two zero-mean source pairing. -/
theorem zeroMeanPairing_twoStep :
    zeroMeanPairingWithBaseGreen .twoStep = (-7 : Rat) / 180 := by
  rw [zeroMeanPairingWithBaseGreen_eq_greenValue]
  rfl

/-- The antipodal zero-mean source pairing. -/
theorem zeroMeanPairing_antipodal :
    zeroMeanPairingWithBaseGreen .antipodal = (-1 : Rat) / 18 := by
  rw [zeroMeanPairingWithBaseGreen_eq_greenValue]
  rfl

/--
Interaction energy obtained from the zero-mean source pairing.

This is the source-side form of the attractive-sign convention `E_int = -G`.
-/
def zeroMeanInteractionEnergyFromPairing (L : IcosaDistanceLayer) : Rat :=
  - zeroMeanPairingWithBaseGreen L

/-- The zero-mean interaction energy is exactly the previous `U=-G` potential. -/
@[simp] theorem zeroMeanInteractionEnergyFromPairing_eq_attractivePotentialValue
    (L : IcosaDistanceLayer) :
    zeroMeanInteractionEnergyFromPairing L = attractivePotentialValue L := by
  unfold zeroMeanInteractionEnergyFromPairing attractivePotentialValue
  rw [zeroMeanPairingWithBaseGreen_eq_greenValue]

/-- Source-side energy is lower at distance 1 than at distance 2. -/
theorem zeroMean_energy_adjacent_lt_twoStep :
    zeroMeanInteractionEnergyFromPairing .adjacent <
      zeroMeanInteractionEnergyFromPairing .twoStep := by
  simpa using potential_adjacent_lt_twoStep

/-- Source-side energy is lower at distance 2 than at distance 3. -/
theorem zeroMean_energy_twoStep_lt_antipodal :
    zeroMeanInteractionEnergyFromPairing .twoStep <
      zeroMeanInteractionEnergyFromPairing .antipodal := by
  simpa using potential_twoStep_lt_antipodal

/-- Source-side energy is lower at distance 1 than at distance 3. -/
theorem zeroMean_energy_adjacent_lt_antipodal :
    zeroMeanInteractionEnergyFromPairing .adjacent <
      zeroMeanInteractionEnergyFromPairing .antipodal := by
  simpa using potential_adjacent_lt_antipodal

/--
Source-side support theorem for the seed attractive-sign route.

The zero-mean convention is not optional on a closed finite graph: it is exactly
what removes the Laplacian zero mode.  Since the Green column has zero mean, the
zero-mean pairing with the Green column reduces to the ordinary Green value;
therefore the previous `U=-G` attractive-sign order is recovered from the source
side.
-/
theorem zeroMean_source_supports_attractive_sign_core :
    weightedLayerSum baseZeroMeanMonopole.profile = 0 ∧
    (∀ L : IcosaDistanceLayer,
      zeroMeanPairingWithBaseGreen L = greenValue L) ∧
    zeroMeanInteractionEnergyFromPairing .adjacent <
      zeroMeanInteractionEnergyFromPairing .twoStep ∧
    zeroMeanInteractionEnergyFromPairing .twoStep <
      zeroMeanInteractionEnergyFromPairing .antipodal := by
  exact ⟨baseZeroMeanMonopole_zeroMean,
    zeroMeanPairingWithBaseGreen_eq_greenValue,
    zeroMean_energy_adjacent_lt_twoStep,
    zeroMean_energy_twoStep_lt_antipodal⟩

/-- Claim labels for the zero-mean monopole source audit. -/
inductive ZeroMeanSourceClaim where
  | definesZeroMeanMonopoleSource
  | provesClosedGraphSourceHasZeroMean
  | linksZeroMeanSourcePairingToGreenValue
  | recoversMinusGreenInteractionEnergy
  | supportsSeedAttractiveSignSourceSide
  | constructsVertexLevelSourceForAllVertices
  | constructsFullPseudoInverseMatrix
  | provesEveryFiniteGraphAttractive
  | provesAllA5MediaAttractive
  | provesCycleSectorAttractive
  | derivesNewtonConstant
  | provesContinuumNewtonLimit
  | provesEquivalencePrinciple
  | provesGRLimit
  | provesFullNewtonGravity
  deriving DecidableEq, Repr

/-- Claims allowed by this zero-mean source file. -/
def IsAllowedZeroMeanSourceClaim : ZeroMeanSourceClaim → Bool
  | .definesZeroMeanMonopoleSource => true
  | .provesClosedGraphSourceHasZeroMean => true
  | .linksZeroMeanSourcePairingToGreenValue => true
  | .recoversMinusGreenInteractionEnergy => true
  | .supportsSeedAttractiveSignSourceSide => true
  | .constructsVertexLevelSourceForAllVertices => false
  | .constructsFullPseudoInverseMatrix => false
  | .provesEveryFiniteGraphAttractive => false
  | .provesAllA5MediaAttractive => false
  | .provesCycleSectorAttractive => false
  | .derivesNewtonConstant => false
  | .provesContinuumNewtonLimit => false
  | .provesEquivalencePrinciple => false
  | .provesGRLimit => false
  | .provesFullNewtonGravity => false

/-- Claims forbidden as being proved by this zero-mean source file. -/
def IsForbiddenAsProvedZeroMeanSourceClaim : ZeroMeanSourceClaim → Bool
  | .definesZeroMeanMonopoleSource => false
  | .provesClosedGraphSourceHasZeroMean => false
  | .linksZeroMeanSourcePairingToGreenValue => false
  | .recoversMinusGreenInteractionEnergy => false
  | .supportsSeedAttractiveSignSourceSide => false
  | .constructsVertexLevelSourceForAllVertices => true
  | .constructsFullPseudoInverseMatrix => true
  | .provesEveryFiniteGraphAttractive => true
  | .provesAllA5MediaAttractive => true
  | .provesCycleSectorAttractive => true
  | .derivesNewtonConstant => true
  | .provesContinuumNewtonLimit => true
  | .provesEquivalencePrinciple => true
  | .provesGRLimit => true
  | .provesFullNewtonGravity => true

@[simp] theorem allowed_definesZeroMeanMonopoleSource :
    IsAllowedZeroMeanSourceClaim .definesZeroMeanMonopoleSource = true := rfl

@[simp] theorem allowed_provesClosedGraphSourceHasZeroMean :
    IsAllowedZeroMeanSourceClaim .provesClosedGraphSourceHasZeroMean = true := rfl

@[simp] theorem allowed_linksZeroMeanSourcePairingToGreenValue :
    IsAllowedZeroMeanSourceClaim .linksZeroMeanSourcePairingToGreenValue = true := rfl

@[simp] theorem allowed_recoversMinusGreenInteractionEnergy :
    IsAllowedZeroMeanSourceClaim .recoversMinusGreenInteractionEnergy = true := rfl

@[simp] theorem allowed_supportsSeedAttractiveSignSourceSide :
    IsAllowedZeroMeanSourceClaim .supportsSeedAttractiveSignSourceSide = true := rfl

@[simp] theorem not_allowed_constructsVertexLevelSourceForAllVertices :
    IsAllowedZeroMeanSourceClaim .constructsVertexLevelSourceForAllVertices = false := rfl

@[simp] theorem not_allowed_constructsFullPseudoInverseMatrix :
    IsAllowedZeroMeanSourceClaim .constructsFullPseudoInverseMatrix = false := rfl

@[simp] theorem not_allowed_provesEveryFiniteGraphAttractive :
    IsAllowedZeroMeanSourceClaim .provesEveryFiniteGraphAttractive = false := rfl

@[simp] theorem not_allowed_provesAllA5MediaAttractive :
    IsAllowedZeroMeanSourceClaim .provesAllA5MediaAttractive = false := rfl

@[simp] theorem not_allowed_provesCycleSectorAttractive :
    IsAllowedZeroMeanSourceClaim .provesCycleSectorAttractive = false := rfl

@[simp] theorem not_allowed_derivesNewtonConstant :
    IsAllowedZeroMeanSourceClaim .derivesNewtonConstant = false := rfl

@[simp] theorem not_allowed_provesContinuumNewtonLimit :
    IsAllowedZeroMeanSourceClaim .provesContinuumNewtonLimit = false := rfl

@[simp] theorem not_allowed_provesEquivalencePrinciple :
    IsAllowedZeroMeanSourceClaim .provesEquivalencePrinciple = false := rfl

@[simp] theorem not_allowed_provesGRLimit :
    IsAllowedZeroMeanSourceClaim .provesGRLimit = false := rfl

@[simp] theorem not_allowed_provesFullNewtonGravity :
    IsAllowedZeroMeanSourceClaim .provesFullNewtonGravity = false := rfl

/-- Positive audit theorem. -/
theorem zero_mean_monopole_source_audit_theorem :
    IsAllowedZeroMeanSourceClaim .definesZeroMeanMonopoleSource = true ∧
    IsAllowedZeroMeanSourceClaim .provesClosedGraphSourceHasZeroMean = true ∧
    IsAllowedZeroMeanSourceClaim .linksZeroMeanSourcePairingToGreenValue = true ∧
    IsAllowedZeroMeanSourceClaim .recoversMinusGreenInteractionEnergy = true ∧
    IsAllowedZeroMeanSourceClaim .supportsSeedAttractiveSignSourceSide = true ∧
    weightedLayerSum baseZeroMeanMonopole.profile = 0 ∧
    (∀ L : IcosaDistanceLayer,
      zeroMeanInteractionEnergyFromPairing L = attractivePotentialValue L) := by
  simp [zeroMeanInteractionEnergyFromPairing_eq_attractivePotentialValue,
    baseZeroMeanMonopole_zeroMean]

/-- Firewall theorem. -/
theorem zero_mean_monopole_source_firewall_theorem :
    IsForbiddenAsProvedZeroMeanSourceClaim .constructsVertexLevelSourceForAllVertices = true ∧
    IsForbiddenAsProvedZeroMeanSourceClaim .constructsFullPseudoInverseMatrix = true ∧
    IsForbiddenAsProvedZeroMeanSourceClaim .provesEveryFiniteGraphAttractive = true ∧
    IsForbiddenAsProvedZeroMeanSourceClaim .provesAllA5MediaAttractive = true ∧
    IsForbiddenAsProvedZeroMeanSourceClaim .provesCycleSectorAttractive = true ∧
    IsForbiddenAsProvedZeroMeanSourceClaim .derivesNewtonConstant = true ∧
    IsForbiddenAsProvedZeroMeanSourceClaim .provesContinuumNewtonLimit = true ∧
    IsForbiddenAsProvedZeroMeanSourceClaim .provesEquivalencePrinciple = true ∧
    IsForbiddenAsProvedZeroMeanSourceClaim .provesGRLimit = true ∧
    IsForbiddenAsProvedZeroMeanSourceClaim .provesFullNewtonGravity = true := by
  simp [IsForbiddenAsProvedZeroMeanSourceClaim]

end ZeroMeanMonopoleSource
end A5Cosmology
