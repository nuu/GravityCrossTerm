/-
  FiniteDifferenceGradientAxial.lean

  Purpose:
  Formalize M14 of §10.1 (gravity cross-term paper v13):

      Define the radial finite-difference gradient

          Δ_d C := C(d + 1) - C(d)

      of a cross-distance kernel C, and prove that the finite-difference
      excess

          δC := C(d_{a'b}) - C(d_{ab})

      is non-trivial only along the a-b axis.  Transverse motion of a
      (preserving graph distance d_{a'b} = d_{ab}) yields δC = 0.

  Role:
  M14 is the §6.2 effective-gradient / axial-localization statement.
  It records the M-layer substrate underlying the static channel
  classification (M18) and the §6.5 gravity-channel readout via the
  P_grav / P_energy→force principle.

  Firewall:
  - This file does NOT derive a continuous gradient or a force law.
  - It does NOT identify the radial FD with a Newtonian force.
  - It does NOT supply the energy-to-force readout (that is P-layer,
    §2.3 P_grav / P_energy→force).
  - It records only finite differences of a function ℕ → ℚ.

  Substrate-specific neighbor adjacency is left to a downstream
  extension (e.g. SimpleGraph adjacency).  This file gives only the
  scalar M-layer skeleton.
-/

import Mathlib

namespace A5Cosmology
namespace FiniteDifferenceGradientAxial

/-- A cross-distance kernel: a function from graph distance to ℚ. -/
abbrev CrossKernel := ℕ → ℚ

/--
Radial finite-difference gradient of a cross-distance kernel:

    Δ_d C := C(d + 1) - C(d).
-/
def radialFD (C : CrossKernel) (d : ℕ) : ℚ := C (d + 1) - C d

/--
Finite-difference excess between two source-separation values:

    δC(d, d') := C(d') - C(d).

Models the change in interaction excess when source a moves to a'
with d_{a'b} = d' and d_{ab} = d.
-/
def excessFD (C : CrossKernel) (d d' : ℕ) : ℚ := C d' - C d

/--
Helper: the forward radial step (d → d+1) gives the radial FD gradient.
-/
theorem excessFD_radial_step
    (C : CrossKernel) (d : ℕ) :
    excessFD C d (d + 1) = radialFD C d := by
  unfold excessFD radialFD
  rfl

/--
Helper: the backward radial step (d+1 → d) gives the negative radial FD.
-/
theorem excessFD_backward_radial_step
    (C : CrossKernel) (d : ℕ) :
    excessFD C (d + 1) d = - radialFD C d := by
  unfold excessFD radialFD
  ring

/--
M14 (transverse vanishing):
If the source separation does not change (d_{a'b} = d_{ab}), then the
finite-difference excess vanishes.  The FD gradient is non-trivial
only along the a-b axis.
-/
theorem excessFD_vanishes_when_distance_unchanged
    (C : CrossKernel) (d d' : ℕ) (h : d' = d) :
    excessFD C d d' = 0 := by
  unfold excessFD
  rw [h]
  ring

/--
Contrapositive form: a non-vanishing finite-difference excess forces
a strict change in source separation.  Hence the gradient direction
is along the a-b axis.
-/
theorem excessFD_nonzero_implies_distance_change
    (C : CrossKernel) (d d' : ℕ) (h : excessFD C d d' ≠ 0) :
    d' ≠ d := by
  intro hd
  exact h (excessFD_vanishes_when_distance_unchanged C d d' hd)

/--
M14 (axial localization, three-case form):

A neighbor move a → a' on the substrate gives d_{a'b} ∈ {d_{ab}-1,
d_{ab}, d_{ab}+1}, and the corresponding δC takes one of three values:

  * d_{a'b} = d_{ab}      ⇒  δC = 0                    (transverse)
  * d_{a'b} = d_{ab} + 1  ⇒  δC = +Δ_{d_{ab}} C        (radial out)
  * d_{a'b} = d_{ab} - 1  ⇒  δC = -Δ_{d_{a'b}} C       (radial in)
-/
theorem axial_localization
    (C : CrossKernel) (d_ab d_a'b : ℕ) :
    (d_a'b = d_ab → excessFD C d_ab d_a'b = 0) ∧
    (d_a'b = d_ab + 1 → excessFD C d_ab d_a'b = radialFD C d_ab) ∧
    (d_a'b + 1 = d_ab → excessFD C d_ab d_a'b = - radialFD C d_a'b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact excessFD_vanishes_when_distance_unchanged C d_ab d_a'b h
  · intro h
    rw [h]
    exact excessFD_radial_step C d_ab
  · intro h
    rw [← h]
    exact excessFD_backward_radial_step C d_a'b

/--
Sign trichotomy of the radial FD gradient at distance d.
This is the algebraic substrate of the static channel classification
(M18 = static_channel_trichotomy in `MinimalDirectionSign.lean`).
-/
theorem radialFD_trichotomy
    (C : CrossKernel) (d : ℕ) :
    radialFD C d > 0 ∨ radialFD C d < 0 ∨ radialFD C d = 0 := by
  rcases lt_trichotomy (radialFD C d) 0 with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl h

/--
Antisymmetry of δC: swapping the endpoints negates the excess.
-/
theorem excessFD_antisymm
    (C : CrossKernel) (d d' : ℕ) :
    excessFD C d d' = - excessFD C d' d := by
  unfold excessFD
  ring

end FiniteDifferenceGradientAxial
end A5Cosmology
