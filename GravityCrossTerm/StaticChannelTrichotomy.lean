/-
  StaticChannelTrichotomy.lean

  Purpose:
  Formalize M18 of §10.1 (gravity cross-term paper v13):

      In a static, symmetric, linear quadratic framework where the
      on-shell interaction energy U depends only on source separation
      d, the conservative channel at d is classified by U(d+1) - U(d)
      into

          attractive  ⇔  U(d+1) > U(d)
          repulsive   ⇔  U(d+1) < U(d)
          neutral     ⇔  U(d+1) = U(d)

      and these are the only three cases.

  Role:
  M18 is the §6.3 channel-classification theorem.  It is a model-M
  classification: it states what conservative channels are admissible
  inside the declared static-symmetric-linear-quadratic framework.

  Resistive (TR-anti-symmetric) channels are EXCLUDED at a different
  level — see M22 = `ResistiveChannelExclusion.lean`.  Together M18
  and M22 form §6.3's complete grammar-scope classification.

  Firewall:
  - This file does NOT prove that gravity is one of the three channels.
  - It does NOT prove the icosahedral seed is attractive (that is M5
    + IcosaAttractivePotentialAudit, §7.1).
  - It does NOT classify wake / dissipative channels (those are
    excluded by M22 at the time-reversal-symmetry level, not classified
    here).

  Note:
  `MinimalDirectionSign.lean` already includes a small trichotomy
  theorem in raw form (without channel labels).  This file gives the
  explicit channel-label form referenced by §10.1 M18.
-/

import Mathlib

namespace A5Cosmology
namespace StaticChannelTrichotomy

/-- The three admissible static conservative channels. -/
inductive StaticChannel where
  | attractive
  | repulsive
  | neutral
  deriving DecidableEq, Repr

/--
Classify a static energy profile U : ℕ → ℚ at distance d by the sign
of U(d+1) - U(d).
-/
noncomputable def channelOf (U : ℕ → ℚ) (d : ℕ) : StaticChannel :=
  if U (d + 1) > U d then StaticChannel.attractive
  else if U (d + 1) < U d then StaticChannel.repulsive
  else StaticChannel.neutral

/-- Sufficient condition: strict increase ⇒ attractive. -/
theorem channelOf_attractive_of_strict_increase
    (U : ℕ → ℚ) (d : ℕ) (h : U (d + 1) > U d) :
    channelOf U d = StaticChannel.attractive := by
  unfold channelOf
  rw [if_pos h]

/-- Sufficient condition: strict decrease ⇒ repulsive. -/
theorem channelOf_repulsive_of_strict_decrease
    (U : ℕ → ℚ) (d : ℕ) (h : U (d + 1) < U d) :
    channelOf U d = StaticChannel.repulsive := by
  unfold channelOf
  have h_not_attr : ¬ U (d + 1) > U d := not_lt.mpr (le_of_lt h)
  rw [if_neg h_not_attr, if_pos h]

/-- Sufficient condition: equality ⇒ neutral. -/
theorem channelOf_neutral_of_eq
    (U : ℕ → ℚ) (d : ℕ) (h : U (d + 1) = U d) :
    channelOf U d = StaticChannel.neutral := by
  unfold channelOf
  have h_not_attr : ¬ U (d + 1) > U d := by rw [h]; exact lt_irrefl _
  have h_not_rep : ¬ U (d + 1) < U d := by rw [h]; exact lt_irrefl _
  rw [if_neg h_not_attr, if_neg h_not_rep]

/--
M18 (static channel trichotomy):
For any static energy profile U : ℕ → ℚ and any distance d : ℕ,
the channel at d falls into exactly one of attractive, repulsive,
or neutral.
-/
theorem static_channel_trichotomy
    (U : ℕ → ℚ) (d : ℕ) :
    channelOf U d = StaticChannel.attractive
    ∨ channelOf U d = StaticChannel.repulsive
    ∨ channelOf U d = StaticChannel.neutral := by
  rcases lt_trichotomy (U (d + 1)) (U d) with h_lt | h_eq | h_gt
  · -- repulsive
    right; left
    exact channelOf_repulsive_of_strict_decrease U d h_lt
  · -- neutral
    right; right
    exact channelOf_neutral_of_eq U d h_eq
  · -- attractive
    left
    exact channelOf_attractive_of_strict_increase U d h_gt

/-- Necessary condition: attractive ⇒ strict increase. -/
theorem strict_increase_of_attractive
    (U : ℕ → ℚ) (d : ℕ) (h : channelOf U d = StaticChannel.attractive) :
    U (d + 1) > U d := by
  rcases lt_trichotomy (U (d + 1)) (U d) with h_lt | h_eq | h_gt
  · rw [channelOf_repulsive_of_strict_decrease U d h_lt] at h
    cases h
  · rw [channelOf_neutral_of_eq U d h_eq] at h
    cases h
  · exact h_gt

/-- Necessary condition: repulsive ⇒ strict decrease. -/
theorem strict_decrease_of_repulsive
    (U : ℕ → ℚ) (d : ℕ) (h : channelOf U d = StaticChannel.repulsive) :
    U (d + 1) < U d := by
  rcases lt_trichotomy (U (d + 1)) (U d) with h_lt | h_eq | h_gt
  · exact h_lt
  · rw [channelOf_neutral_of_eq U d h_eq] at h
    cases h
  · rw [channelOf_attractive_of_strict_increase U d h_gt] at h
    cases h

/-- Necessary condition: neutral ⇒ equality. -/
theorem eq_of_neutral
    (U : ℕ → ℚ) (d : ℕ) (h : channelOf U d = StaticChannel.neutral) :
    U (d + 1) = U d := by
  rcases lt_trichotomy (U (d + 1)) (U d) with h_lt | h_eq | h_gt
  · rw [channelOf_repulsive_of_strict_decrease U d h_lt] at h
    cases h
  · exact h_eq
  · rw [channelOf_attractive_of_strict_increase U d h_gt] at h
    cases h

/-- Iff form: attractive iff strict increase. -/
theorem channelOf_attractive_iff
    (U : ℕ → ℚ) (d : ℕ) :
    channelOf U d = StaticChannel.attractive ↔ U (d + 1) > U d :=
  ⟨strict_increase_of_attractive U d, channelOf_attractive_of_strict_increase U d⟩

/-- Iff form: repulsive iff strict decrease. -/
theorem channelOf_repulsive_iff
    (U : ℕ → ℚ) (d : ℕ) :
    channelOf U d = StaticChannel.repulsive ↔ U (d + 1) < U d :=
  ⟨strict_decrease_of_repulsive U d, channelOf_repulsive_of_strict_decrease U d⟩

/-- Iff form: neutral iff equality. -/
theorem channelOf_neutral_iff
    (U : ℕ → ℚ) (d : ℕ) :
    channelOf U d = StaticChannel.neutral ↔ U (d + 1) = U d :=
  ⟨eq_of_neutral U d, channelOf_neutral_of_eq U d⟩

/--
Mutual exclusion: for fixed (U, d), at most one of the three labels
is realized.
-/
theorem attractive_excludes_repulsive
    (U : ℕ → ℚ) (d : ℕ)
    (h_attr : channelOf U d = StaticChannel.attractive) :
    channelOf U d ≠ StaticChannel.repulsive := by
  intro h_rep
  rw [h_attr] at h_rep
  cases h_rep

theorem attractive_excludes_neutral
    (U : ℕ → ℚ) (d : ℕ)
    (h_attr : channelOf U d = StaticChannel.attractive) :
    channelOf U d ≠ StaticChannel.neutral := by
  intro h_neu
  rw [h_attr] at h_neu
  cases h_neu

theorem repulsive_excludes_neutral
    (U : ℕ → ℚ) (d : ℕ)
    (h_rep : channelOf U d = StaticChannel.repulsive) :
    channelOf U d ≠ StaticChannel.neutral := by
  intro h_neu
  rw [h_rep] at h_neu
  cases h_neu

end StaticChannelTrichotomy
end A5Cosmology
