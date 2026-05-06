/-
  MinimalDirectionSign.lean

  Purpose:
  Formalize the M-layer core behind the claim:

    In a static symmetric quadratic medium with no primitive background
    direction, the minimal endogenous carrier of a two-source direction sign
    is the cross term.

  Firewall:
  - This does not prove Newton gravity.
  - This does not prove that the finite medium is physical space.
  - This does not classify all possible dynamical / dissipative / wake channels.
  - It proves only the static quadratic model statement under the declared grammar.
-/

import Mathlib

open Finset
open scoped BigOperators

namespace A5Cosmology
namespace MinimalDirectionSign

/-- Finite scalar deformation field. -/
abbrev Field (ι : Type*) := ι → ℚ

/-- Doubled mass quadratic energy: avoids `1/2`. -/
def Energy2 {ι : Type*} [Fintype ι] (u : Field ι) : ℚ :=
  ∑ x, u x * u x

/-- Mass quadratic cross term. -/
def Cross {ι : Type*} [Fintype ι] (u v : Field ι) : ℚ :=
  ∑ x, u x * v x

/-- Doubled interaction excess. -/
def InteractionExcess2 {ι : Type*} [Fintype ι] (u v : Field ι) : ℚ :=
  Energy2 (fun x => u x + v x) - Energy2 u - Energy2 v

/--
M_cross:
In a quadratic medium, the two-source interaction excess is the cross term.
With doubled energy, the factor is `2`.
-/
theorem interaction_excess2_eq_two_cross
    {ι : Type*} [Fintype ι]
    (u v : Field ι) :
    InteractionExcess2 u v = 2 * Cross u v := by
  unfold InteractionExcess2 Energy2 Cross
  have h_expand :
      (∑ x, (u x + v x) * (u x + v x))
        = (∑ x, u x * u x) + (∑ x, v x * v x) + 2 * (∑ x, u x * v x) := by
    calc
      (∑ x, (u x + v x) * (u x + v x))
          = ∑ x, (u x * u x + v x * v x + 2 * (u x * v x)) := by
              apply Finset.sum_congr rfl
              intro x _
              ring
      _ = (∑ x, u x * u x) + (∑ x, v x * v x) + 2 * (∑ x, u x * v x) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
              rw [← Finset.mul_sum]
  rw [h_expand]
  ring

/--
Possible formal carriers of a two-source direction sign.

This is a grammar of candidate terms, not a physical ontology.
The point is to separate:
- self terms,
- external-background terms,
- quadratic cross term,
- higher-order corrections,
- dynamical / dissipative terms.
-/
inductive Carrier where
  | selfA       -- E(u_a)
  | selfB       -- E(u_b)
  | externalA   -- <f, u_a>, requires external witness f
  | externalB   -- <f, u_b>, requires external witness f
  | cross       -- <u_a, Q u_b>
  | higher      -- u_a^2 u_b, u_a u_b^2, ...
  | dynamic     -- velocity / wake / memory / dissipation
  deriving DecidableEq, Repr

namespace Carrier

/-- Does the candidate contain both source fields? -/
def usesBothSources : Carrier → Bool
  | selfA => false
  | selfB => false
  | externalA => false
  | externalB => false
  | cross => true
  | higher => true
  | dynamic => true

/-- Does the candidate require an external direction / witness? -/
def requiresExternalWitness : Carrier → Bool
  | selfA => false
  | selfB => false
  | externalA => true
  | externalB => true
  | cross => false
  | higher => false
  | dynamic => false

/-- Is the candidate inside the static quadratic model class? -/
def isStaticQuadratic : Carrier → Bool
  | selfA => true
  | selfB => true
  | externalA => false
  | externalB => false
  | cross => true
  | higher => false
  | dynamic => false

/-- Is the candidate an internal, non-external, two-source, static quadratic carrier? -/
def isMinimalDirectionSignCandidate (c : Carrier) : Prop :=
  c.usesBothSources = true ∧
  c.requiresExternalWitness = false ∧
  c.isStaticQuadratic = true

end Carrier

open Carrier

/-- The cross term is an internal static quadratic two-source carrier. -/
theorem cross_is_minimal_direction_sign_candidate :
    Carrier.isMinimalDirectionSignCandidate Carrier.cross := by
  simp [Carrier.isMinimalDirectionSignCandidate,
        Carrier.usesBothSources,
        Carrier.requiresExternalWitness,
        Carrier.isStaticQuadratic]

/--
M_sign:
Within the declared grammar of static symmetric quadratic candidates,
the only internal two-source carrier is the cross term.
-/
theorem minimal_direction_sign_carrier_eq_cross
    (c : Carrier)
    (h : Carrier.isMinimalDirectionSignCandidate c) :
    c = Carrier.cross := by
  rcases h with ⟨hBoth, hNoExt, hQuad⟩
  cases c <;>
    simp [Carrier.isMinimalDirectionSignCandidate,
          Carrier.usesBothSources,
          Carrier.requiresExternalWitness,
          Carrier.isStaticQuadratic] at hBoth hNoExt hQuad ⊢

/-- Self terms do not contain both sources. -/
theorem selfA_not_two_source :
    Carrier.usesBothSources Carrier.selfA = false := by
  rfl

theorem selfB_not_two_source :
    Carrier.usesBothSources Carrier.selfB = false := by
  rfl

/-- Therefore self terms cannot be minimal two-source direction-sign carriers. -/
theorem selfA_not_minimal_direction_sign_candidate :
    ¬ Carrier.isMinimalDirectionSignCandidate Carrier.selfA := by
  intro h
  rcases h with ⟨hBoth, _, _⟩
  simp [Carrier.usesBothSources] at hBoth

theorem selfB_not_minimal_direction_sign_candidate :
    ¬ Carrier.isMinimalDirectionSignCandidate Carrier.selfB := by
  intro h
  rcases h with ⟨hBoth, _, _⟩
  simp [Carrier.usesBothSources] at hBoth

/-- External linear terms require an external witness. -/
theorem externalA_requires_witness :
    Carrier.requiresExternalWitness Carrier.externalA = true := by
  rfl

theorem externalB_requires_witness :
    Carrier.requiresExternalWitness Carrier.externalB = true := by
  rfl

/-- Hence external terms are not internal minimal direction-sign carriers. -/
theorem externalA_not_minimal_direction_sign_candidate :
    ¬ Carrier.isMinimalDirectionSignCandidate Carrier.externalA := by
  intro h
  rcases h with ⟨_, hNoExt, _⟩
  simp [Carrier.requiresExternalWitness] at hNoExt

theorem externalB_not_minimal_direction_sign_candidate :
    ¬ Carrier.isMinimalDirectionSignCandidate Carrier.externalB := by
  intro h
  rcases h with ⟨_, hNoExt, _⟩
  simp [Carrier.requiresExternalWitness] at hNoExt

/-- Higher-order terms are outside the quadratic model class. -/
theorem higher_not_static_quadratic :
    Carrier.isStaticQuadratic Carrier.higher = false := by
  rfl

/-- Dynamic / wake / dissipative terms are outside the static quadratic model class. -/
theorem dynamic_not_static_quadratic :
    Carrier.isStaticQuadratic Carrier.dynamic = false := by
  rfl

theorem higher_not_minimal_direction_sign_candidate :
    ¬ Carrier.isMinimalDirectionSignCandidate Carrier.higher := by
  intro h
  rcases h with ⟨_, _, hQuad⟩
  simp [Carrier.isStaticQuadratic] at hQuad

theorem dynamic_not_minimal_direction_sign_candidate :
    ¬ Carrier.isMinimalDirectionSignCandidate Carrier.dynamic := by
  intro h
  rcases h with ⟨_, _, hQuad⟩
  simp [Carrier.isStaticQuadratic] at hQuad

/--
Main audit theorem:
Under the declared static symmetric quadratic grammar with no primitive
background direction, the cross term is the unique minimal endogenous
carrier of a two-source direction sign.
-/
theorem cross_unique_minimal_endogenous_direction_sign :
    ∀ c : Carrier,
      Carrier.isMinimalDirectionSignCandidate c ↔ c = Carrier.cross := by
  intro c
  constructor
  · intro h
    exact minimal_direction_sign_carrier_eq_cross c h
  · intro h
    subst h
    exact cross_is_minimal_direction_sign_candidate

/-- Static conservative separation-channel classification. -/
inductive StaticChannel where
  | attractive
  | repulsive
  | neutral
  deriving DecidableEq, Repr

/--
Classify a static conservative channel by the sign of
`U(d+1)-U(d)`.
-/
noncomputable def classifyStaticChannel
    (U : ℕ → ℚ) (d : ℕ) : StaticChannel :=
  if U (d+1) > U d then
    StaticChannel.attractive
  else if U (d+1) < U d then
    StaticChannel.repulsive
  else
    StaticChannel.neutral

/--
For any static energy profile U(d), the local channel is attractive,
repulsive, or neutral. This is trichotomy of an ordered field.
-/
theorem static_channel_trichotomy
    (U : ℕ → ℚ) (d : ℕ) :
    U (d+1) > U d ∨ U (d+1) < U d ∨ U (d+1) = U d := by
  rcases lt_trichotomy (U (d+1)) (U d) with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · exact Or.inr (Or.inr heq)
  · exact Or.inl hgt

/--
Friction / wake / memory channels are represented by `Carrier.dynamic`.
They are outside the static quadratic grammar.
-/
theorem friction_not_static_quadratic :
    Carrier.isStaticQuadratic Carrier.dynamic = false := by
  rfl

/--
Therefore frictional channels are not candidates for the minimal
static quadratic direction sign.
-/
theorem friction_not_minimal_direction_sign_candidate :
    ¬ Carrier.isMinimalDirectionSignCandidate Carrier.dynamic := by
  exact dynamic_not_minimal_direction_sign_candidate

end MinimalDirectionSign
end A5Cosmology
