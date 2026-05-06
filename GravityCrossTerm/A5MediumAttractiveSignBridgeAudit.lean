/-
  A5MediumAttractiveSignBridgeAudit.lean

  A₅ cosmology / finite-graph gravity route.

  Purpose:
  Bridge-audit layer for the Attractive Sign Theorem programme.

  Previous files establish the seed-graph M-layer core:

    * `IcosaGreenFunctionTable.lean`
        fixes the distance-layer Green table of the seed icosahedral graph Γ₀
        and proves `G₁ > G₂ > G₃`.

    * `IcosaAttractivePotentialAudit.lean`
        reads the interaction potential as `U(r) = -G(r)` and proves
        `U₁ < U₂ < U₃`.

    * `AttractiveSignTheoremIcosa.lean`
        packages this as a finite seed-graph attractive-sign theorem for
        zero-mean monopole pairs.

  This file does NOT generalize that theorem to every A₅ finite medium.
  Instead it records the exact bridge conditions required before the seed
  theorem may be transported to an A₅ medium:

    1. seed icosahedral attractive-sign core is available;
    2. the target medium has an admissible Γ₀-type Green-order profile;
    3. physical sources are identified with zero-mean gradient monopoles;
    4. interaction energy is read through the relaxed `-G` convention;
    5. physical motion is supplied by a separate energy-lowering bridge;
    6. cycle-sector, continuum, GR, and Newton-constant claims remain firewalled.

  Scope:
  This is a bridge audit.  It is intentionally weaker than a full gravity
  theorem and stronger than an informal statement: it says precisely which
  claims are allowed and which claims remain forbidden.
-/

import GravityCrossTerm.AttractiveSignTheoremIcosa

namespace A5Cosmology
namespace A5MediumAttractiveSignBridgeAudit

open AttractiveSignTheoremIcosa

/--
Bridge conditions required to transport the seed attractive-sign theorem to an
A₅ finite medium.

The fields are intentionally propositional.  This file does not prove them for
a general medium; it records the minimal interface that a later file must fill.
-/
structure A5AttractiveSignBridgeInput where
  seedCoreAvailable : Prop
  targetHasAdmissibleGreenOrder : Prop
  sourcesAreZeroMeanGradientMonopoles : Prop
  interactionEnergyUsesMinusGreen : Prop
  motionFollowsEnergyLowering : Prop
  cycleSectorSeparated : Prop

/-- All bridge conditions are present. -/
def BridgeInputComplete (B : A5AttractiveSignBridgeInput) : Prop :=
  B.seedCoreAvailable ∧
  B.targetHasAdmissibleGreenOrder ∧
  B.sourcesAreZeroMeanGradientMonopoles ∧
  B.interactionEnergyUsesMinusGreen ∧
  B.motionFollowsEnergyLowering ∧
  B.cycleSectorSeparated

/-- Conditional attractive sign for an admissible A₅ medium. -/
def ConditionalA5MediumAttractiveSign (B : A5AttractiveSignBridgeInput) : Prop :=
  BridgeInputComplete B

/--
The seed Γ₀ attractive-sign theorem is available as an imported M-layer core.
-/
theorem seed_icosa_attractive_sign_core_available :
    AttractiveEnergyLoweringMove twoStepPair adjacentPair ∧
    AttractiveEnergyLoweringMove antipodalPair twoStepPair ∧
    AttractiveEnergyLoweringMove antipodalPair adjacentPair := by
  exact attractive_sign_theorem_seed_icosa

/--
If all bridge inputs are supplied, one may state a conditional A₅-medium
attractive-sign result.

This theorem is deliberately tautological: it prevents silent promotion from
"seed graph theorem" to "all A₅ media" by forcing the bridge assumptions to be
named.
-/
theorem complete_bridge_input_yields_conditional_a5_attractive_sign
    (B : A5AttractiveSignBridgeInput)
    (hB : BridgeInputComplete B) :
    ConditionalA5MediumAttractiveSign B := by
  exact hB

/-- Claim labels for the A₅-medium attractive-sign bridge audit. -/
inductive A5MediumAttractiveSignBridgeClaim where
  | importsSeedIcosaAttractiveSignCore
  | requiresAdmissibleGreenOrderForTargetMedium
  | requiresZeroMeanGradientMonopoleSourceBridge
  | requiresMinusGreenInteractionEnergyBridge
  | requiresEnergyLoweringMotionBridge
  | separatesCycleSectorFromGradientAttraction
  | statesOnlyConditionalA5MediumAttractiveSign
  | provesAttractionForEveryA5Medium
  | provesAttractionForEveryFiniteGraph
  | provesCycleSectorAttraction
  | derivesNewtonConstant
  | provesContinuumNewtonLimit
  | provesEquivalencePrinciple
  | provesGRLimit
  | provesFullNewtonGravity
  deriving DecidableEq, Repr

/-- Claims allowed by this bridge audit. -/
def IsAllowedA5MediumAttractiveSignBridgeClaim :
    A5MediumAttractiveSignBridgeClaim → Bool
  | .importsSeedIcosaAttractiveSignCore => true
  | .requiresAdmissibleGreenOrderForTargetMedium => true
  | .requiresZeroMeanGradientMonopoleSourceBridge => true
  | .requiresMinusGreenInteractionEnergyBridge => true
  | .requiresEnergyLoweringMotionBridge => true
  | .separatesCycleSectorFromGradientAttraction => true
  | .statesOnlyConditionalA5MediumAttractiveSign => true
  | .provesAttractionForEveryA5Medium => false
  | .provesAttractionForEveryFiniteGraph => false
  | .provesCycleSectorAttraction => false
  | .derivesNewtonConstant => false
  | .provesContinuumNewtonLimit => false
  | .provesEquivalencePrinciple => false
  | .provesGRLimit => false
  | .provesFullNewtonGravity => false

/-- Claims forbidden as being proved by this bridge audit. -/
def IsForbiddenAsProvedA5MediumAttractiveSignBridgeClaim :
    A5MediumAttractiveSignBridgeClaim → Bool
  | .importsSeedIcosaAttractiveSignCore => false
  | .requiresAdmissibleGreenOrderForTargetMedium => false
  | .requiresZeroMeanGradientMonopoleSourceBridge => false
  | .requiresMinusGreenInteractionEnergyBridge => false
  | .requiresEnergyLoweringMotionBridge => false
  | .separatesCycleSectorFromGradientAttraction => false
  | .statesOnlyConditionalA5MediumAttractiveSign => false
  | .provesAttractionForEveryA5Medium => true
  | .provesAttractionForEveryFiniteGraph => true
  | .provesCycleSectorAttraction => true
  | .derivesNewtonConstant => true
  | .provesContinuumNewtonLimit => true
  | .provesEquivalencePrinciple => true
  | .provesGRLimit => true
  | .provesFullNewtonGravity => true

@[simp] theorem allowed_importsSeedIcosaAttractiveSignCore :
    IsAllowedA5MediumAttractiveSignBridgeClaim
      .importsSeedIcosaAttractiveSignCore = true := rfl

@[simp] theorem allowed_requiresAdmissibleGreenOrderForTargetMedium :
    IsAllowedA5MediumAttractiveSignBridgeClaim
      .requiresAdmissibleGreenOrderForTargetMedium = true := rfl

@[simp] theorem allowed_requiresZeroMeanGradientMonopoleSourceBridge :
    IsAllowedA5MediumAttractiveSignBridgeClaim
      .requiresZeroMeanGradientMonopoleSourceBridge = true := rfl

@[simp] theorem allowed_requiresMinusGreenInteractionEnergyBridge :
    IsAllowedA5MediumAttractiveSignBridgeClaim
      .requiresMinusGreenInteractionEnergyBridge = true := rfl

@[simp] theorem allowed_requiresEnergyLoweringMotionBridge :
    IsAllowedA5MediumAttractiveSignBridgeClaim
      .requiresEnergyLoweringMotionBridge = true := rfl

@[simp] theorem allowed_separatesCycleSectorFromGradientAttraction :
    IsAllowedA5MediumAttractiveSignBridgeClaim
      .separatesCycleSectorFromGradientAttraction = true := rfl

@[simp] theorem allowed_statesOnlyConditionalA5MediumAttractiveSign :
    IsAllowedA5MediumAttractiveSignBridgeClaim
      .statesOnlyConditionalA5MediumAttractiveSign = true := rfl

@[simp] theorem not_allowed_provesAttractionForEveryA5Medium :
    IsAllowedA5MediumAttractiveSignBridgeClaim
      .provesAttractionForEveryA5Medium = false := rfl

@[simp] theorem not_allowed_provesAttractionForEveryFiniteGraph :
    IsAllowedA5MediumAttractiveSignBridgeClaim
      .provesAttractionForEveryFiniteGraph = false := rfl

@[simp] theorem not_allowed_provesCycleSectorAttraction :
    IsAllowedA5MediumAttractiveSignBridgeClaim
      .provesCycleSectorAttraction = false := rfl

@[simp] theorem not_allowed_derivesNewtonConstant :
    IsAllowedA5MediumAttractiveSignBridgeClaim
      .derivesNewtonConstant = false := rfl

@[simp] theorem not_allowed_provesContinuumNewtonLimit :
    IsAllowedA5MediumAttractiveSignBridgeClaim
      .provesContinuumNewtonLimit = false := rfl

@[simp] theorem not_allowed_provesEquivalencePrinciple :
    IsAllowedA5MediumAttractiveSignBridgeClaim
      .provesEquivalencePrinciple = false := rfl

@[simp] theorem not_allowed_provesGRLimit :
    IsAllowedA5MediumAttractiveSignBridgeClaim
      .provesGRLimit = false := rfl

@[simp] theorem not_allowed_provesFullNewtonGravity :
    IsAllowedA5MediumAttractiveSignBridgeClaim
      .provesFullNewtonGravity = false := rfl

@[simp] theorem forbidden_provesAttractionForEveryA5Medium :
    IsForbiddenAsProvedA5MediumAttractiveSignBridgeClaim
      .provesAttractionForEveryA5Medium = true := rfl

@[simp] theorem forbidden_provesAttractionForEveryFiniteGraph :
    IsForbiddenAsProvedA5MediumAttractiveSignBridgeClaim
      .provesAttractionForEveryFiniteGraph = true := rfl

@[simp] theorem forbidden_provesCycleSectorAttraction :
    IsForbiddenAsProvedA5MediumAttractiveSignBridgeClaim
      .provesCycleSectorAttraction = true := rfl

@[simp] theorem forbidden_derivesNewtonConstant :
    IsForbiddenAsProvedA5MediumAttractiveSignBridgeClaim
      .derivesNewtonConstant = true := rfl

@[simp] theorem forbidden_provesContinuumNewtonLimit :
    IsForbiddenAsProvedA5MediumAttractiveSignBridgeClaim
      .provesContinuumNewtonLimit = true := rfl

@[simp] theorem forbidden_provesEquivalencePrinciple :
    IsForbiddenAsProvedA5MediumAttractiveSignBridgeClaim
      .provesEquivalencePrinciple = true := rfl

@[simp] theorem forbidden_provesGRLimit :
    IsForbiddenAsProvedA5MediumAttractiveSignBridgeClaim
      .provesGRLimit = true := rfl

@[simp] theorem forbidden_provesFullNewtonGravity :
    IsForbiddenAsProvedA5MediumAttractiveSignBridgeClaim
      .provesFullNewtonGravity = true := rfl

/-- Main audit theorem: the permitted bridge claims are exactly conditional. -/
theorem a5_medium_attractive_sign_bridge_audit_theorem :
    IsAllowedA5MediumAttractiveSignBridgeClaim
      .importsSeedIcosaAttractiveSignCore = true ∧
    IsAllowedA5MediumAttractiveSignBridgeClaim
      .requiresAdmissibleGreenOrderForTargetMedium = true ∧
    IsAllowedA5MediumAttractiveSignBridgeClaim
      .requiresZeroMeanGradientMonopoleSourceBridge = true ∧
    IsAllowedA5MediumAttractiveSignBridgeClaim
      .requiresMinusGreenInteractionEnergyBridge = true ∧
    IsAllowedA5MediumAttractiveSignBridgeClaim
      .requiresEnergyLoweringMotionBridge = true ∧
    IsAllowedA5MediumAttractiveSignBridgeClaim
      .separatesCycleSectorFromGradientAttraction = true ∧
    IsAllowedA5MediumAttractiveSignBridgeClaim
      .statesOnlyConditionalA5MediumAttractiveSign = true := by
  simp [IsAllowedA5MediumAttractiveSignBridgeClaim]

/-- Main firewall theorem: the bridge audit is not full gravity. -/
theorem a5_medium_attractive_sign_bridge_firewall_theorem :
    IsForbiddenAsProvedA5MediumAttractiveSignBridgeClaim
      .provesAttractionForEveryA5Medium = true ∧
    IsForbiddenAsProvedA5MediumAttractiveSignBridgeClaim
      .provesAttractionForEveryFiniteGraph = true ∧
    IsForbiddenAsProvedA5MediumAttractiveSignBridgeClaim
      .provesCycleSectorAttraction = true ∧
    IsForbiddenAsProvedA5MediumAttractiveSignBridgeClaim
      .derivesNewtonConstant = true ∧
    IsForbiddenAsProvedA5MediumAttractiveSignBridgeClaim
      .provesContinuumNewtonLimit = true ∧
    IsForbiddenAsProvedA5MediumAttractiveSignBridgeClaim
      .provesEquivalencePrinciple = true ∧
    IsForbiddenAsProvedA5MediumAttractiveSignBridgeClaim
      .provesGRLimit = true ∧
    IsForbiddenAsProvedA5MediumAttractiveSignBridgeClaim
      .provesFullNewtonGravity = true := by
  simp [IsForbiddenAsProvedA5MediumAttractiveSignBridgeClaim]

/--
Connection to the seed theorem and its own firewall.

The seed theorem is available, and the bridge layer simultaneously refuses to
promote it to unconditional attraction in every A₅ medium.
-/
theorem seed_core_plus_bridge_firewall :
    (AttractiveEnergyLoweringMove twoStepPair adjacentPair ∧
      AttractiveEnergyLoweringMove antipodalPair twoStepPair ∧
      AttractiveEnergyLoweringMove antipodalPair adjacentPair) ∧
    IsForbiddenAsProvedA5MediumAttractiveSignBridgeClaim
      .provesAttractionForEveryA5Medium = true ∧
    IsForbiddenAsProvedA5MediumAttractiveSignBridgeClaim
      .provesCycleSectorAttraction = true ∧
    IsForbiddenAsProvedA5MediumAttractiveSignBridgeClaim
      .provesFullNewtonGravity = true := by
  exact ⟨seed_icosa_attractive_sign_core_available,
    forbidden_provesAttractionForEveryA5Medium,
    forbidden_provesCycleSectorAttraction,
    forbidden_provesFullNewtonGravity⟩

end A5MediumAttractiveSignBridgeAudit
end A5Cosmology
