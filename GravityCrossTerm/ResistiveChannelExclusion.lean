/-
  ResistiveChannelExclusion.lean

  Purpose:
  Formalize M22 of §10.1 (gravity cross-term paper v13):

      A time-reversal symmetric static-symmetric-linear-quadratic
      framework structurally excludes time-reversal anti-symmetric
      resistive channels.

      Hence resistive forces (linear friction F ~ -γ ẋ, quadratic
      resistance F ~ -β ẋ|ẋ|, Coulomb friction, memory kernels,
      wake force, retardation, Lindblad dissipation, ...) cannot be
      derived inside the static framework.  They are routed to
      downstream wake / dissipation bridges (Open Bridge G₃) and to
      nonlinear / dynamic extensions.

  Role:
  M22 is a grammar-scope audit, NOT a physical no-go theorem.  It
  states that the static framework's time-reversal symmetry is
  incompatible with TR-anti-symmetric force channels.

  Together with M18 (`StaticChannelTrichotomy.lean`), M22 completes
  the §6.3 channel classification: M18 enumerates the three
  conservative channels (attractive / repulsive / neutral) admissible
  inside the framework, and M22 excludes the resistive channel type
  that lies outside the framework.

  Firewall:
  - This file does NOT prove that resistive channels do not exist.
  - It does NOT prove that wake / dissipation cannot arise via
    coarse-graining (that is the content of Open Bridge G₅,
    fluctuation-dissipation, etc.).
  - It records ONLY that the static-symmetric-linear-quadratic
    grammar admits no resistive channel as a microscopic conservative
    derivation.

  Note:
  `MinimalDirectionSign.lean` records the carrier-grammar form
  (`dynamic_not_minimal_direction_sign_candidate`,
  `friction_not_minimal_direction_sign_candidate`) at the carrier
  level.  This file gives the time-reversal-symmetry form referenced
  by §10.1 M22 directly.
-/

import Mathlib

namespace A5Cosmology
namespace ResistiveChannelExclusion

/--
Time-reversal of a trajectory γ : ℝ → T:

    (T γ)(t) := γ(-t).
-/
def timeReverse {T : Type*} (γ : ℝ → T) : ℝ → T := fun t => γ (-t)

/--
A scalar channel functional F : (ℝ → T) → ℚ is time-reversal symmetric
if F(γ) = F(timeReverse γ) for every trajectory γ.

The static-symmetric-linear-quadratic framework of §6.3 admits only
such functionals as conservative channels.
-/
def IsTimeReversalSymmetric {T : Type*} (F : (ℝ → T) → ℚ) : Prop :=
  ∀ γ : ℝ → T, F γ = F (timeReverse γ)

/--
A scalar channel functional F is time-reversal anti-symmetric if

    F(γ) = - F(timeReverse γ).

Resistive forces (friction, dissipation, wake, memory-kernel reaction)
are TR-anti-symmetric.
-/
def IsTimeReversalAntiSymmetric {T : Type*} (F : (ℝ → T) → ℚ) : Prop :=
  ∀ γ : ℝ → T, F γ = - F (timeReverse γ)

/--
Core M22 algebraic lemma:
A functional that is BOTH time-reversal symmetric and time-reversal
anti-symmetric must be identically zero on every trajectory.

This is a pure parity / linear-algebra fact.  It is the structural
core of M22.
-/
theorem zero_of_TR_symmetric_and_antisym
    {T : Type*} (F : (ℝ → T) → ℚ)
    (h_sym : IsTimeReversalSymmetric F)
    (h_anti : IsTimeReversalAntiSymmetric F)
    (γ : ℝ → T) :
    F γ = 0 := by
  have h1 : F γ = F (timeReverse γ) := h_sym γ
  have h2 : F γ = - F (timeReverse γ) := h_anti γ
  linarith

/--
Resistive channel: a channel functional that is TR-anti-symmetric
AND non-zero on at least one trajectory.

The non-zero clause excludes the trivial channel F ≡ 0, which is
both TR-symmetric and TR-anti-symmetric but carries no force.
-/
def IsResistive {T : Type*} (F : (ℝ → T) → ℚ) : Prop :=
  IsTimeReversalAntiSymmetric F ∧ ∃ γ : ℝ → T, F γ ≠ 0

/--
M22 (resistive channel exclusion):
A time-reversal symmetric static framework cannot host a resistive
channel.

This is the direct time-reversal-symmetry form of the carrier-grammar
exclusion `dynamic_not_minimal_direction_sign_candidate` in
`MinimalDirectionSign.lean`.
-/
theorem TR_symmetric_excludes_resistive
    {T : Type*} (F : (ℝ → T) → ℚ)
    (h_sym : IsTimeReversalSymmetric F) :
    ¬ IsResistive F := by
  rintro ⟨h_anti, γ, hγ⟩
  exact hγ (zero_of_TR_symmetric_and_antisym F h_sym h_anti γ)

/--
Trivial channel: F ≡ 0.  It is both TR-symmetric and TR-anti-symmetric
but is NOT resistive (because the non-zero clause fails).
-/
def trivialChannel {T : Type*} : (ℝ → T) → ℚ := fun _ => 0

theorem trivialChannel_TR_sym {T : Type*} :
    IsTimeReversalSymmetric (trivialChannel : (ℝ → T) → ℚ) := by
  intro _
  unfold trivialChannel
  rfl

theorem trivialChannel_TR_antisym {T : Type*} :
    IsTimeReversalAntiSymmetric (trivialChannel : (ℝ → T) → ℚ) := by
  intro _
  unfold trivialChannel
  ring

theorem trivialChannel_not_resistive {T : Type*} :
    ¬ IsResistive (trivialChannel : (ℝ → T) → ℚ) := by
  rintro ⟨_, γ, hγ⟩
  apply hγ
  rfl

/--
Contrapositive form: a resistive channel cannot be derived from a
time-reversal symmetric framework.  Equivalently: if F is resistive,
then F is NOT TR-symmetric.
-/
theorem resistive_not_TR_symmetric
    {T : Type*} (F : (ℝ → T) → ℚ)
    (h_res : IsResistive F) :
    ¬ IsTimeReversalSymmetric F := by
  intro h_sym
  exact TR_symmetric_excludes_resistive F h_sym h_res

end ResistiveChannelExclusion
end A5Cosmology
