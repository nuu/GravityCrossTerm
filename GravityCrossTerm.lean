/-
  GravityCrossTerm.lean

  Root module for the unified gravity cross-term paper v13 Lean audit project.

  This project covers all 23 §10.1 M-claims of the paper "Gravity as a
  Cross-Term Effective Gradient: Source-Position Dependence and
  Spherical-Symmetry Breaking in an A₅-Seeded Finite Medium"
  (v13 self-contained first-paper revision).

  Mapping to §10.1 M-claims:

    Existing seed-graph foundation:
      M1, M2     →  IcosaLaplacianMatrix       (|V|=12, shells (1,5,5,1), L G = δ - 1/12)
      M3, M4, M5 →  IcosaGreenFunctionTable    (G₀..G₃, ordering G₁>G₂>G₃)
      M5+P_grav  →  IcosaAttractivePotentialAudit (U(r):=−G(r), U₁<U₂<U₃)
      M17 (基底) →  ZeroMeanMonopoleSource     (ρ₀ = δ - (1/12)·1)
      M17        →  EquilibriumGreenEnergy     (E_eq cross term = -G(a,b))
      §7.1 anchor→  AttractiveSignTheoremIcosa
      §7.5 audit →  A5MediumAttractiveSignBridgeAudit
      §11.4 audit→  GradientMonopoleAdmissibilityAudit
      M23        →  MinimalDirectionSign       (carrier-scope grammar, build OK)

    New M-layer audits (Batch 1–6):
      M6         →  SingleSourceShellUniformity
      M7         →  SingleSourceStabInvariance
      M8         →  PolarizationBookkeepingGeneralQ
      M9         →  LinearResponseGrammar
      M10        →  OverlapDistancePairFunctorial
      M11        →  OverlapStabReduction
      M12        →  DistanceKernelLocalization (cross_distance_kernel)
      M13        →  MassCrossProfileOrdering
      M14        →  FiniteDifferenceGradientAxial
      M15        →  ShellCountSquareAnsatzFirewall
      M18        →  StaticChannelTrichotomy
      M20*       →  DistanceKernelLocalization (distance_kernel_localization)
      M20a       →  DistanceKernelLocalization (self_energy_independence)
      M21        →  CrossProfileNonvanishingA5
      M22        →  ResistiveChannelExclusion

  Verification case extensions (post-§10.1):
      M12 ext    →  NbodyKernelHierarchy       (ν_k hierarchy, N-body frustration onset)

  Firewall:
  This project does NOT establish:
    - Newton's law / inverse-square scaling / Newton's constant
    - Continuum / GR / equivalence principle limits
    - Quantum-side address-relaxation duality
    - Substrate uniqueness of the A₅ icosahedral seed
    - Non-integrability of any continuum N-body problem
    - Dynamic realization of the N-body frustration thresholds
      (this remains Open Bridge G_6, addressed by future simulation /
       relaxation-dynamics work)
  These remain Open Bridges per the paper's §10–§11 disclosure.
-/

-- Existing seed-graph foundation (with cross-imports; order respects dependency tree)
import GravityCrossTerm.IcosaGreenFunctionTable
import GravityCrossTerm.IcosaLaplacianMatrix
import GravityCrossTerm.ZeroMeanMonopoleSource
import GravityCrossTerm.EquilibriumGreenEnergy
import GravityCrossTerm.IcosaAttractivePotentialAudit
import GravityCrossTerm.AttractiveSignTheoremIcosa
import GravityCrossTerm.A5MediumAttractiveSignBridgeAudit
import GravityCrossTerm.GradientMonopoleAdmissibilityAudit
import GravityCrossTerm.MinimalDirectionSign

-- New M-layer audits (each self-contained with import Mathlib only)
import GravityCrossTerm.ShellCountSquareAnsatzFirewall
import GravityCrossTerm.PolarizationBookkeepingGeneralQ
import GravityCrossTerm.LinearResponseGrammar
import GravityCrossTerm.OverlapDistancePairFunctorial
import GravityCrossTerm.FiniteDifferenceGradientAxial
import GravityCrossTerm.StaticChannelTrichotomy
import GravityCrossTerm.ResistiveChannelExclusion
import GravityCrossTerm.SingleSourceShellUniformity
import GravityCrossTerm.SingleSourceStabInvariance
import GravityCrossTerm.OverlapStabReduction
import GravityCrossTerm.DistanceKernelLocalization
import GravityCrossTerm.CrossProfileNonvanishingA5
import GravityCrossTerm.MassCrossProfileOrdering

-- Verification case extensions (self-contained with import Mathlib only)
import GravityCrossTerm.NbodyKernelHierarchy
import GravityCrossTerm.IcosaNBodyFrustrationAudit
