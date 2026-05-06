/-
  EquilibriumGreenEnergy.lean

  A₅ cosmology / finite-graph gravity route.

  Purpose:
  Package the finite-dimensional Green-energy reading behind the seed
  attractive-sign theorem.

  The continuous-looking variational expression

      E[φ] = 1/2 φᵀ L φ - φᵀ ρ

  is used here only through its finite-dimensional relaxed-energy algebra:

      E_eq(ρ) = -1/2 ρᵀ G ρ.

  For two zero-mean monopole sources with Green pairing G(a,b), expansion gives

      E_eq(a+b) - E_eq(a) - E_eq(b) = -G(a,b).

  `ZeroMeanMonopoleSource.lean` already proves that the zero-mean source
  pairing with the seed Green column reduces to the distance-layer Green value.
  This file records the corresponding equilibrium-energy cross-term extraction
  and connects it to the existing attractive potential `U = -G`.

  Scope:
  This file is an algebraic audit of the equilibrium-energy sign convention.
  It does not construct a full vertex-level Moore--Penrose pseudo-inverse,
  does not prove minimization for arbitrary matrices, and does not prove a
  continuum Newton limit, equivalence principle, GR limit, or full gravity.
-/

import GravityCrossTerm.ZeroMeanMonopoleSource

namespace A5Cosmology
namespace EquilibriumGreenEnergy

open IcosaGreenFunctionTable
open IcosaLaplacianMatrix
open ZeroMeanMonopoleSource

/--
The formal relaxed Green energy associated with a scalar Green pairing value.

This is the finite-dimensional algebraic reading of
`E_eq(ρ) = -1/2 ρᵀ G ρ` after the field variable has been eliminated.
-/
def relaxedGreenEnergy (rhoGrho : Rat) : Rat :=
  - ((1 : Rat) / 2) * rhoGrho

/-- The self-pairing of a seed zero-mean monopole source. -/
def seedSelfGreenPairing : Rat :=
  greenValue .self

/-- The relaxed energy of one normalized seed zero-mean monopole. -/
def singleMonopoleRelaxedEnergy : Rat :=
  relaxedGreenEnergy seedSelfGreenPairing

/--
The Green quadratic form for a two-monopole configuration at distance layer `L`.

For two equal zero-mean monopoles, the quadratic Green pairing is

  G(a,a) + G(b,b) + 2G(a,b).

In the seed distance-layer model, both self terms equal `G₀`, and the cross
pairing is `zeroMeanPairingWithBaseGreen L`.
-/
def twoMonopoleGreenQuadratic (L : IcosaDistanceLayer) : Rat :=
  seedSelfGreenPairing + seedSelfGreenPairing +
    2 * zeroMeanPairingWithBaseGreen L

/-- The relaxed equilibrium energy of the two-monopole configuration. -/
def twoMonopoleRelaxedEnergy (L : IcosaDistanceLayer) : Rat :=
  relaxedGreenEnergy (twoMonopoleGreenQuadratic L)

/--
The interaction energy extracted by subtracting the two self energies.

This is the finite-dimensional cross term:

  E_eq(a+b) - E_eq(a) - E_eq(b).
-/
def extractedInteractionEnergy (L : IcosaDistanceLayer) : Rat :=
  twoMonopoleRelaxedEnergy L -
    singleMonopoleRelaxedEnergy - singleMonopoleRelaxedEnergy

@[simp] theorem relaxedGreenEnergy_eq (x : Rat) :
    relaxedGreenEnergy x = - ((1 : Rat) / 2) * x := rfl

@[simp] theorem seedSelfGreenPairing_eq :
    seedSelfGreenPairing = (7 : Rat) / 36 := rfl

@[simp] theorem singleMonopoleRelaxedEnergy_eq :
    singleMonopoleRelaxedEnergy = (-7 : Rat) / 72 := by
  norm_num [singleMonopoleRelaxedEnergy, relaxedGreenEnergy,
    seedSelfGreenPairing, greenValue]

/-- The two-source Green quadratic can be written using the layer Green value. -/
theorem twoMonopoleGreenQuadratic_eq_self_plus_cross (L : IcosaDistanceLayer) :
    twoMonopoleGreenQuadratic L =
      seedSelfGreenPairing + seedSelfGreenPairing + 2 * greenValue L := by
  unfold twoMonopoleGreenQuadratic
  rw [zeroMeanPairingWithBaseGreen_eq_greenValue]

/--
Equilibrium Green-energy cross-term extraction.

Expanding `E_eq = -1/2 ρᵀGρ` for a two-monopole configuration and subtracting
both self energies leaves exactly `-G(a,b)`.
-/
theorem extractedInteractionEnergy_eq_minus_green (L : IcosaDistanceLayer) :
    extractedInteractionEnergy L = - greenValue L := by
  unfold extractedInteractionEnergy twoMonopoleRelaxedEnergy
    singleMonopoleRelaxedEnergy relaxedGreenEnergy
  rw [twoMonopoleGreenQuadratic_eq_self_plus_cross]
  ring

/-- The extracted cross term is exactly the previous zero-mean interaction energy. -/
theorem extractedInteractionEnergy_eq_zeroMeanInteraction
    (L : IcosaDistanceLayer) :
    extractedInteractionEnergy L = zeroMeanInteractionEnergyFromPairing L := by
  rw [extractedInteractionEnergy_eq_minus_green]
  unfold zeroMeanInteractionEnergyFromPairing
  rw [zeroMeanPairingWithBaseGreen_eq_greenValue]

/-- The extracted cross term is exactly the attractive potential `U=-G`. -/
theorem extractedInteractionEnergy_eq_attractivePotentialValue
    (L : IcosaDistanceLayer) :
    extractedInteractionEnergy L = attractivePotentialValue L := by
  rw [extractedInteractionEnergy_eq_zeroMeanInteraction]
  exact zeroMeanInteractionEnergyFromPairing_eq_attractivePotentialValue L

/-- The extracted equilibrium interaction energy is lower at distance 1 than distance 2. -/
theorem extracted_energy_adjacent_lt_twoStep :
    extractedInteractionEnergy .adjacent < extractedInteractionEnergy .twoStep := by
  calc
    extractedInteractionEnergy .adjacent =
        zeroMeanInteractionEnergyFromPairing .adjacent :=
          extractedInteractionEnergy_eq_zeroMeanInteraction .adjacent
    _ < zeroMeanInteractionEnergyFromPairing .twoStep :=
          zeroMean_energy_adjacent_lt_twoStep
    _ = extractedInteractionEnergy .twoStep :=
          (extractedInteractionEnergy_eq_zeroMeanInteraction .twoStep).symm

/-- The extracted equilibrium interaction energy is lower at distance 2 than distance 3. -/
theorem extracted_energy_twoStep_lt_antipodal :
    extractedInteractionEnergy .twoStep < extractedInteractionEnergy .antipodal := by
  calc
    extractedInteractionEnergy .twoStep =
        zeroMeanInteractionEnergyFromPairing .twoStep :=
          extractedInteractionEnergy_eq_zeroMeanInteraction .twoStep
    _ < zeroMeanInteractionEnergyFromPairing .antipodal :=
          zeroMean_energy_twoStep_lt_antipodal
    _ = extractedInteractionEnergy .antipodal :=
          (extractedInteractionEnergy_eq_zeroMeanInteraction .antipodal).symm

/-- The extracted equilibrium interaction energy is lower at distance 1 than distance 3. -/
theorem extracted_energy_adjacent_lt_antipodal :
    extractedInteractionEnergy .adjacent < extractedInteractionEnergy .antipodal := by
  calc
    extractedInteractionEnergy .adjacent =
        zeroMeanInteractionEnergyFromPairing .adjacent :=
          extractedInteractionEnergy_eq_zeroMeanInteraction .adjacent
    _ < zeroMeanInteractionEnergyFromPairing .antipodal :=
          zeroMean_energy_adjacent_lt_antipodal
    _ = extractedInteractionEnergy .antipodal :=
          (extractedInteractionEnergy_eq_zeroMeanInteraction .antipodal).symm

/--
Energy-side attractive sign theorem for the seed icosahedral graph.

The cross term extracted from the relaxed energy `E_eq=-1/2 ρᵀGρ` is lower for
closer off-diagonal distance layers.
-/
theorem equilibrium_green_energy_supports_attractive_sign :
    extractedInteractionEnergy .adjacent < extractedInteractionEnergy .twoStep ∧
    extractedInteractionEnergy .twoStep < extractedInteractionEnergy .antipodal ∧
    extractedInteractionEnergy .adjacent < extractedInteractionEnergy .antipodal := by
  exact ⟨extracted_energy_adjacent_lt_twoStep,
    extracted_energy_twoStep_lt_antipodal,
    extracted_energy_adjacent_lt_antipodal⟩

/-- Claim labels for the equilibrium Green-energy audit. -/
inductive EquilibriumGreenEnergyClaim where
  | definesRelaxedGreenEnergy
  | extractsCrossTermFromTwoSourceEnergy
  | recoversMinusGreenInteraction
  | connectsEnergyFunctionalToAttractivePotential
  | supportsSeedAttractiveSignEnergySide
  | provesGeneralMatrixMinimization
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

/-- Claims allowed by this file. -/
def IsAllowedEquilibriumGreenEnergyClaim : EquilibriumGreenEnergyClaim → Bool
  | .definesRelaxedGreenEnergy => true
  | .extractsCrossTermFromTwoSourceEnergy => true
  | .recoversMinusGreenInteraction => true
  | .connectsEnergyFunctionalToAttractivePotential => true
  | .supportsSeedAttractiveSignEnergySide => true
  | .provesGeneralMatrixMinimization => false
  | .constructsFullPseudoInverseMatrix => false
  | .provesEveryFiniteGraphAttractive => false
  | .provesAllA5MediaAttractive => false
  | .provesCycleSectorAttractive => false
  | .derivesNewtonConstant => false
  | .provesContinuumNewtonLimit => false
  | .provesEquivalencePrinciple => false
  | .provesGRLimit => false
  | .provesFullNewtonGravity => false

/-- Claims explicitly forbidden as being proved by this file. -/
def IsForbiddenAsProvedEquilibriumGreenEnergyClaim : EquilibriumGreenEnergyClaim → Bool
  | .definesRelaxedGreenEnergy => false
  | .extractsCrossTermFromTwoSourceEnergy => false
  | .recoversMinusGreenInteraction => false
  | .connectsEnergyFunctionalToAttractivePotential => false
  | .supportsSeedAttractiveSignEnergySide => false
  | .provesGeneralMatrixMinimization => true
  | .constructsFullPseudoInverseMatrix => true
  | .provesEveryFiniteGraphAttractive => true
  | .provesAllA5MediaAttractive => true
  | .provesCycleSectorAttractive => true
  | .derivesNewtonConstant => true
  | .provesContinuumNewtonLimit => true
  | .provesEquivalencePrinciple => true
  | .provesGRLimit => true
  | .provesFullNewtonGravity => true

@[simp] theorem allowed_definesRelaxedGreenEnergy :
    IsAllowedEquilibriumGreenEnergyClaim .definesRelaxedGreenEnergy = true := rfl

@[simp] theorem allowed_extractsCrossTermFromTwoSourceEnergy :
    IsAllowedEquilibriumGreenEnergyClaim .extractsCrossTermFromTwoSourceEnergy = true := rfl

@[simp] theorem allowed_recoversMinusGreenInteraction :
    IsAllowedEquilibriumGreenEnergyClaim .recoversMinusGreenInteraction = true := rfl

@[simp] theorem allowed_connectsEnergyFunctionalToAttractivePotential :
    IsAllowedEquilibriumGreenEnergyClaim .connectsEnergyFunctionalToAttractivePotential = true := rfl

@[simp] theorem allowed_supportsSeedAttractiveSignEnergySide :
    IsAllowedEquilibriumGreenEnergyClaim .supportsSeedAttractiveSignEnergySide = true := rfl

@[simp] theorem not_allowed_provesGeneralMatrixMinimization :
    IsAllowedEquilibriumGreenEnergyClaim .provesGeneralMatrixMinimization = false := rfl

@[simp] theorem not_allowed_constructsFullPseudoInverseMatrix :
    IsAllowedEquilibriumGreenEnergyClaim .constructsFullPseudoInverseMatrix = false := rfl

@[simp] theorem not_allowed_provesEveryFiniteGraphAttractive :
    IsAllowedEquilibriumGreenEnergyClaim .provesEveryFiniteGraphAttractive = false := rfl

@[simp] theorem not_allowed_provesAllA5MediaAttractive :
    IsAllowedEquilibriumGreenEnergyClaim .provesAllA5MediaAttractive = false := rfl

@[simp] theorem not_allowed_provesCycleSectorAttractive :
    IsAllowedEquilibriumGreenEnergyClaim .provesCycleSectorAttractive = false := rfl

@[simp] theorem not_allowed_derivesNewtonConstant :
    IsAllowedEquilibriumGreenEnergyClaim .derivesNewtonConstant = false := rfl

@[simp] theorem not_allowed_provesContinuumNewtonLimit :
    IsAllowedEquilibriumGreenEnergyClaim .provesContinuumNewtonLimit = false := rfl

@[simp] theorem not_allowed_provesEquivalencePrinciple :
    IsAllowedEquilibriumGreenEnergyClaim .provesEquivalencePrinciple = false := rfl

@[simp] theorem not_allowed_provesGRLimit :
    IsAllowedEquilibriumGreenEnergyClaim .provesGRLimit = false := rfl

@[simp] theorem not_allowed_provesFullNewtonGravity :
    IsAllowedEquilibriumGreenEnergyClaim .provesFullNewtonGravity = false := rfl

/-- Positive audit theorem for equilibrium Green-energy extraction. -/
theorem equilibrium_green_energy_audit_theorem :
    IsAllowedEquilibriumGreenEnergyClaim .definesRelaxedGreenEnergy = true ∧
    IsAllowedEquilibriumGreenEnergyClaim .extractsCrossTermFromTwoSourceEnergy = true ∧
    IsAllowedEquilibriumGreenEnergyClaim .recoversMinusGreenInteraction = true ∧
    IsAllowedEquilibriumGreenEnergyClaim .connectsEnergyFunctionalToAttractivePotential = true ∧
    IsAllowedEquilibriumGreenEnergyClaim .supportsSeedAttractiveSignEnergySide = true ∧
    (∀ L : IcosaDistanceLayer,
      extractedInteractionEnergy L = attractivePotentialValue L) ∧
    extractedInteractionEnergy .adjacent < extractedInteractionEnergy .twoStep ∧
    extractedInteractionEnergy .twoStep < extractedInteractionEnergy .antipodal := by
  exact ⟨rfl, rfl, rfl, rfl, rfl,
    extractedInteractionEnergy_eq_attractivePotentialValue,
    extracted_energy_adjacent_lt_twoStep,
    extracted_energy_twoStep_lt_antipodal⟩

/-- Firewall theorem for overclaims not established by this file. -/
theorem equilibrium_green_energy_firewall_theorem :
    IsForbiddenAsProvedEquilibriumGreenEnergyClaim .provesGeneralMatrixMinimization = true ∧
    IsForbiddenAsProvedEquilibriumGreenEnergyClaim .constructsFullPseudoInverseMatrix = true ∧
    IsForbiddenAsProvedEquilibriumGreenEnergyClaim .provesEveryFiniteGraphAttractive = true ∧
    IsForbiddenAsProvedEquilibriumGreenEnergyClaim .provesAllA5MediaAttractive = true ∧
    IsForbiddenAsProvedEquilibriumGreenEnergyClaim .provesCycleSectorAttractive = true ∧
    IsForbiddenAsProvedEquilibriumGreenEnergyClaim .derivesNewtonConstant = true ∧
    IsForbiddenAsProvedEquilibriumGreenEnergyClaim .provesContinuumNewtonLimit = true ∧
    IsForbiddenAsProvedEquilibriumGreenEnergyClaim .provesEquivalencePrinciple = true ∧
    IsForbiddenAsProvedEquilibriumGreenEnergyClaim .provesGRLimit = true ∧
    IsForbiddenAsProvedEquilibriumGreenEnergyClaim .provesFullNewtonGravity = true := by
  simp [IsForbiddenAsProvedEquilibriumGreenEnergyClaim]

end EquilibriumGreenEnergy
end A5Cosmology
