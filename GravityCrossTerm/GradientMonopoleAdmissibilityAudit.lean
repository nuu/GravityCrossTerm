/-
  GradientMonopoleAdmissibilityAudit.lean

  A₅ cosmology / finite-graph gravity route.

  Purpose:
  Isolate the admissibility condition under which the seed attractive-sign
  theorem is allowed to be used.

  The previous files establish a seed icosahedral attractive-sign core:

    * `IcosaLaplacianMatrix.lean` records the radial Poisson equation
      `L G = δ₀ - (1/12)·1` for the seed Green profile.

    * `ZeroMeanMonopoleSource.lean` packages the source convention
      `ρ₀ = δ₀ - (1/12)·1`.

    * `EquilibriumGreenEnergy.lean` extracts
      `E_eq(a+b)-E_eq(a)-E_eq(b) = -G(a,b)`.

  This file records the exact source-sector restriction:

      attractive sign is licensed for gradient zero-mean monopole sources,
      not for arbitrary source deformations and not for the cycle sector.

  Scope:
  This is an admissibility audit.  It does not prove that every physical source
  is a gradient monopole, does not prove attraction for cycle-sector sources,
  and does not prove full Newtonian gravity, a continuum limit, an equivalence
  principle, or a GR limit.
-/

import GravityCrossTerm.EquilibriumGreenEnergy
import GravityCrossTerm.A5MediumAttractiveSignBridgeAudit

namespace A5Cosmology
namespace GradientMonopoleAdmissibilityAudit

open IcosaGreenFunctionTable
open ZeroMeanMonopoleSource
open EquilibriumGreenEnergy
open A5MediumAttractiveSignBridgeAudit

/-- Coarse Hodge-sector labels for source deformations. -/
inductive SourceSector where
  | gradient
  | cycle
  | mixed
  | unknown
  deriving DecidableEq, Repr

/-- Coarse source-profile labels relevant to the attractive-sign route. -/
inductive SourceProfileKind where
  | zeroMeanMonopole
  | zeroMeanNonMonopole
  | nonZeroMean
  | arbitrary
  deriving DecidableEq, Repr

/--
Source-sector admissibility data for applying the seed attractive-sign theorem.

The fields are propositional on purpose: later files may fill them for richer
A₅ media.  This file only records that all four conditions are required.
-/
structure SourceAdmissibility where
  sector : SourceSector
  profileKind : SourceProfileKind
  sectorIsGradient : Prop
  profileIsZeroMeanMonopole : Prop
  energyPairingUsesGreen : Prop
  cycleSectorExcluded : Prop

/-- The source is admissible for the current attractive-sign theorem. -/
def IsAdmissibleGradientMonopoleSource (S : SourceAdmissibility) : Prop :=
  S.sector = .gradient ∧
  S.profileKind = .zeroMeanMonopole ∧
  S.sectorIsGradient ∧
  S.profileIsZeroMeanMonopole ∧
  S.energyPairingUsesGreen ∧
  S.cycleSectorExcluded

/-- Bool-level sector permission used for claim audits. -/
def SectorAllowedForAttractiveSign : SourceSector → Bool
  | .gradient => true
  | .cycle => false
  | .mixed => false
  | .unknown => false

/-- Bool-level profile permission used for claim audits. -/
def ProfileAllowedForAttractiveSign : SourceProfileKind → Bool
  | .zeroMeanMonopole => true
  | .zeroMeanNonMonopole => false
  | .nonZeroMean => false
  | .arbitrary => false

@[simp] theorem sector_gradient_allowed :
    SectorAllowedForAttractiveSign .gradient = true := rfl

@[simp] theorem sector_cycle_not_allowed :
    SectorAllowedForAttractiveSign .cycle = false := rfl

@[simp] theorem sector_mixed_not_allowed :
    SectorAllowedForAttractiveSign .mixed = false := rfl

@[simp] theorem sector_unknown_not_allowed :
    SectorAllowedForAttractiveSign .unknown = false := rfl

@[simp] theorem profile_zeroMeanMonopole_allowed :
    ProfileAllowedForAttractiveSign .zeroMeanMonopole = true := rfl

@[simp] theorem profile_zeroMeanNonMonopole_not_allowed :
    ProfileAllowedForAttractiveSign .zeroMeanNonMonopole = false := rfl

@[simp] theorem profile_nonZeroMean_not_allowed :
    ProfileAllowedForAttractiveSign .nonZeroMean = false := rfl

@[simp] theorem profile_arbitrary_not_allowed :
    ProfileAllowedForAttractiveSign .arbitrary = false := rfl

/-- The seed source used in the previous files is admissible by construction. -/
def seedGradientZeroMeanMonopoleAdmissibility : SourceAdmissibility where
  sector := .gradient
  profileKind := .zeroMeanMonopole
  sectorIsGradient := True
  profileIsZeroMeanMonopole := True
  energyPairingUsesGreen := True
  cycleSectorExcluded := True

/-- The seed source satisfies all admissibility requirements. -/
theorem seed_gradient_zeroMean_monopole_is_admissible :
    IsAdmissibleGradientMonopoleSource
      seedGradientZeroMeanMonopoleAdmissibility := by
  simp [IsAdmissibleGradientMonopoleSource,
    seedGradientZeroMeanMonopoleAdmissibility]

/--
Admissibility is precisely what allows the source-side Green pairing already
proved in `ZeroMeanMonopoleSource.lean` to be used as an attractive-sign input.
-/
theorem admissible_source_recovers_minus_green_interaction
    (hS : IsAdmissibleGradientMonopoleSource
      seedGradientZeroMeanMonopoleAdmissibility) :
    (∀ L : IcosaDistanceLayer,
      zeroMeanInteractionEnergyFromPairing L = attractivePotentialValue L) := by
  intro L
  exact zeroMeanInteractionEnergyFromPairing_eq_attractivePotentialValue L

/--
For an admissible gradient zero-mean monopole source, the seed energy ordering
from `EquilibriumGreenEnergy.lean` is available.
-/
theorem admissible_gradient_monopole_supports_seed_energy_order
    (hS : IsAdmissibleGradientMonopoleSource
      seedGradientZeroMeanMonopoleAdmissibility) :
    extractedInteractionEnergy .adjacent < extractedInteractionEnergy .twoStep ∧
    extractedInteractionEnergy .twoStep < extractedInteractionEnergy .antipodal ∧
    extractedInteractionEnergy .adjacent < extractedInteractionEnergy .antipodal := by
  exact equilibrium_green_energy_supports_attractive_sign

/--
Cycle-sector sources are explicitly not licensed by the current theorem.

This is a firewall statement, not a theorem that cycle-sector interactions are
repulsive.  It only says that the present attractive-sign proof does not apply
there.
-/
theorem cycle_sector_not_licensed_by_current_attractive_sign_audit :
    SectorAllowedForAttractiveSign .cycle = false := rfl

/-- Mixed-sector sources are also not licensed without an additional projection. -/
theorem mixed_sector_not_licensed_without_projection :
    SectorAllowedForAttractiveSign .mixed = false := rfl

/-- Non-zero-mean sources are not licensed on a closed finite graph. -/
theorem nonZeroMean_profile_not_licensed_on_closed_graph :
    ProfileAllowedForAttractiveSign .nonZeroMean = false := rfl

/--
Build the source-related component of an A₅-medium attractive-sign bridge input.

The target Green order, minus-G energy convention, motion bridge, and cycle
separation are still explicit assumptions; this function merely shows where the
admissible-source hypothesis plugs into the bridge interface.
-/
def sourceAdmissibilityAsBridgeInput (S : SourceAdmissibility)
    (targetHasGreenOrder : Prop)
    (motionBridge : Prop) : A5AttractiveSignBridgeInput where
  seedCoreAvailable := True
  targetHasAdmissibleGreenOrder := targetHasGreenOrder
  sourcesAreZeroMeanGradientMonopoles := IsAdmissibleGradientMonopoleSource S
  interactionEnergyUsesMinusGreen := S.energyPairingUsesGreen
  motionFollowsEnergyLowering := motionBridge
  cycleSectorSeparated := S.cycleSectorExcluded

/--
The seed admissible source supplies the source-condition field of the bridge
interface.
-/
theorem seed_admissibility_supplies_bridge_source_condition
    (targetHasGreenOrder motionBridge : Prop) :
    (sourceAdmissibilityAsBridgeInput
      seedGradientZeroMeanMonopoleAdmissibility
      targetHasGreenOrder motionBridge).sourcesAreZeroMeanGradientMonopoles := by
  exact seed_gradient_zeroMean_monopole_is_admissible

/-- Claim labels for the gradient-monopole admissibility audit. -/
inductive GradientMonopoleAdmissibilityClaim where
  | definesGradientSectorSourceCondition
  | definesZeroMeanMonopoleProfileCondition
  | licensesSeedAttractionForGradientZeroMeanMonopoles
  | connectsAdmissibleSourceToMinusGreenEnergy
  | separatesCycleSectorFromGradientAttraction
  | suppliesSourceFieldForA5MediumBridge
  | provesEverySourceIsGradientMonopole
  | provesCycleSectorAttractive
  | provesMixedSectorAttractive
  | provesNonZeroMeanSourcesAdmissible
  | derivesNewtonConstant
  | provesContinuumNewtonLimit
  | provesEquivalencePrinciple
  | provesGRLimit
  | provesFullNewtonGravity
  deriving DecidableEq, Repr

/-- Claims allowed by this admissibility audit. -/
def IsAllowedGradientMonopoleAdmissibilityClaim :
    GradientMonopoleAdmissibilityClaim → Bool
  | .definesGradientSectorSourceCondition => true
  | .definesZeroMeanMonopoleProfileCondition => true
  | .licensesSeedAttractionForGradientZeroMeanMonopoles => true
  | .connectsAdmissibleSourceToMinusGreenEnergy => true
  | .separatesCycleSectorFromGradientAttraction => true
  | .suppliesSourceFieldForA5MediumBridge => true
  | .provesEverySourceIsGradientMonopole => false
  | .provesCycleSectorAttractive => false
  | .provesMixedSectorAttractive => false
  | .provesNonZeroMeanSourcesAdmissible => false
  | .derivesNewtonConstant => false
  | .provesContinuumNewtonLimit => false
  | .provesEquivalencePrinciple => false
  | .provesGRLimit => false
  | .provesFullNewtonGravity => false

/-- Claims forbidden as being proved by this admissibility audit. -/
def IsForbiddenAsProvedGradientMonopoleAdmissibilityClaim :
    GradientMonopoleAdmissibilityClaim → Bool
  | .definesGradientSectorSourceCondition => false
  | .definesZeroMeanMonopoleProfileCondition => false
  | .licensesSeedAttractionForGradientZeroMeanMonopoles => false
  | .connectsAdmissibleSourceToMinusGreenEnergy => false
  | .separatesCycleSectorFromGradientAttraction => false
  | .suppliesSourceFieldForA5MediumBridge => false
  | .provesEverySourceIsGradientMonopole => true
  | .provesCycleSectorAttractive => true
  | .provesMixedSectorAttractive => true
  | .provesNonZeroMeanSourcesAdmissible => true
  | .derivesNewtonConstant => true
  | .provesContinuumNewtonLimit => true
  | .provesEquivalencePrinciple => true
  | .provesGRLimit => true
  | .provesFullNewtonGravity => true

@[simp] theorem allowed_definesGradientSectorSourceCondition :
    IsAllowedGradientMonopoleAdmissibilityClaim
      .definesGradientSectorSourceCondition = true := rfl

@[simp] theorem allowed_definesZeroMeanMonopoleProfileCondition :
    IsAllowedGradientMonopoleAdmissibilityClaim
      .definesZeroMeanMonopoleProfileCondition = true := rfl

@[simp] theorem allowed_licensesSeedAttractionForGradientZeroMeanMonopoles :
    IsAllowedGradientMonopoleAdmissibilityClaim
      .licensesSeedAttractionForGradientZeroMeanMonopoles = true := rfl

@[simp] theorem allowed_connectsAdmissibleSourceToMinusGreenEnergy :
    IsAllowedGradientMonopoleAdmissibilityClaim
      .connectsAdmissibleSourceToMinusGreenEnergy = true := rfl

@[simp] theorem allowed_separatesCycleSectorFromGradientAttraction :
    IsAllowedGradientMonopoleAdmissibilityClaim
      .separatesCycleSectorFromGradientAttraction = true := rfl

@[simp] theorem allowed_suppliesSourceFieldForA5MediumBridge :
    IsAllowedGradientMonopoleAdmissibilityClaim
      .suppliesSourceFieldForA5MediumBridge = true := rfl

@[simp] theorem not_allowed_provesEverySourceIsGradientMonopole :
    IsAllowedGradientMonopoleAdmissibilityClaim
      .provesEverySourceIsGradientMonopole = false := rfl

@[simp] theorem not_allowed_provesCycleSectorAttractive :
    IsAllowedGradientMonopoleAdmissibilityClaim
      .provesCycleSectorAttractive = false := rfl

@[simp] theorem not_allowed_provesMixedSectorAttractive :
    IsAllowedGradientMonopoleAdmissibilityClaim
      .provesMixedSectorAttractive = false := rfl

@[simp] theorem not_allowed_provesNonZeroMeanSourcesAdmissible :
    IsAllowedGradientMonopoleAdmissibilityClaim
      .provesNonZeroMeanSourcesAdmissible = false := rfl

@[simp] theorem not_allowed_derivesNewtonConstant :
    IsAllowedGradientMonopoleAdmissibilityClaim .derivesNewtonConstant = false := rfl

@[simp] theorem not_allowed_provesContinuumNewtonLimit :
    IsAllowedGradientMonopoleAdmissibilityClaim .provesContinuumNewtonLimit = false := rfl

@[simp] theorem not_allowed_provesEquivalencePrinciple :
    IsAllowedGradientMonopoleAdmissibilityClaim .provesEquivalencePrinciple = false := rfl

@[simp] theorem not_allowed_provesGRLimit :
    IsAllowedGradientMonopoleAdmissibilityClaim .provesGRLimit = false := rfl

@[simp] theorem not_allowed_provesFullNewtonGravity :
    IsAllowedGradientMonopoleAdmissibilityClaim .provesFullNewtonGravity = false := rfl

/-- Positive audit theorem for the gradient-monopole admissibility layer. -/
theorem gradient_monopole_admissibility_audit_theorem :
    IsAllowedGradientMonopoleAdmissibilityClaim
      .definesGradientSectorSourceCondition = true ∧
    IsAllowedGradientMonopoleAdmissibilityClaim
      .definesZeroMeanMonopoleProfileCondition = true ∧
    IsAllowedGradientMonopoleAdmissibilityClaim
      .licensesSeedAttractionForGradientZeroMeanMonopoles = true ∧
    IsAllowedGradientMonopoleAdmissibilityClaim
      .connectsAdmissibleSourceToMinusGreenEnergy = true ∧
    IsAllowedGradientMonopoleAdmissibilityClaim
      .separatesCycleSectorFromGradientAttraction = true ∧
    IsAllowedGradientMonopoleAdmissibilityClaim
      .suppliesSourceFieldForA5MediumBridge = true ∧
    IsAdmissibleGradientMonopoleSource
      seedGradientZeroMeanMonopoleAdmissibility ∧
    SectorAllowedForAttractiveSign .gradient = true ∧
    SectorAllowedForAttractiveSign .cycle = false ∧
    ProfileAllowedForAttractiveSign .zeroMeanMonopole = true ∧
    ProfileAllowedForAttractiveSign .nonZeroMean = false ∧
    extractedInteractionEnergy .adjacent < extractedInteractionEnergy .twoStep ∧
    extractedInteractionEnergy .twoStep < extractedInteractionEnergy .antipodal := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
    seed_gradient_zeroMean_monopole_is_admissible,
    rfl, rfl, rfl, rfl,
    extracted_energy_adjacent_lt_twoStep,
    extracted_energy_twoStep_lt_antipodal⟩

/-- Firewall theorem for overclaims excluded by this admissibility layer. -/
theorem gradient_monopole_admissibility_firewall_theorem :
    IsForbiddenAsProvedGradientMonopoleAdmissibilityClaim
      .provesEverySourceIsGradientMonopole = true ∧
    IsForbiddenAsProvedGradientMonopoleAdmissibilityClaim
      .provesCycleSectorAttractive = true ∧
    IsForbiddenAsProvedGradientMonopoleAdmissibilityClaim
      .provesMixedSectorAttractive = true ∧
    IsForbiddenAsProvedGradientMonopoleAdmissibilityClaim
      .provesNonZeroMeanSourcesAdmissible = true ∧
    IsForbiddenAsProvedGradientMonopoleAdmissibilityClaim
      .derivesNewtonConstant = true ∧
    IsForbiddenAsProvedGradientMonopoleAdmissibilityClaim
      .provesContinuumNewtonLimit = true ∧
    IsForbiddenAsProvedGradientMonopoleAdmissibilityClaim
      .provesEquivalencePrinciple = true ∧
    IsForbiddenAsProvedGradientMonopoleAdmissibilityClaim
      .provesGRLimit = true ∧
    IsForbiddenAsProvedGradientMonopoleAdmissibilityClaim
      .provesFullNewtonGravity = true := by
  simp [IsForbiddenAsProvedGradientMonopoleAdmissibilityClaim]

/--
Connection theorem: source admissibility plus equilibrium Green energy gives the
current seed attractive-sign core, but does not license cycle-sector attraction.
-/
theorem admissibility_plus_energy_order_with_cycle_firewall :
    IsAdmissibleGradientMonopoleSource
      seedGradientZeroMeanMonopoleAdmissibility ∧
    extractedInteractionEnergy .adjacent < extractedInteractionEnergy .twoStep ∧
    extractedInteractionEnergy .twoStep < extractedInteractionEnergy .antipodal ∧
    SectorAllowedForAttractiveSign .cycle = false ∧
    IsForbiddenAsProvedGradientMonopoleAdmissibilityClaim
      .provesCycleSectorAttractive = true := by
  exact ⟨seed_gradient_zeroMean_monopole_is_admissible,
    extracted_energy_adjacent_lt_twoStep,
    extracted_energy_twoStep_lt_antipodal,
    rfl,
    rfl⟩

end GradientMonopoleAdmissibilityAudit
end A5Cosmology
