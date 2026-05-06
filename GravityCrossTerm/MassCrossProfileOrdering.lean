/-
  MassCrossProfileOrdering.lean

  Purpose:
  Formalize M13 of §10.1 (gravity cross-term paper v13):

      Mass-overlap diagnostic ordering:
      h_I(1) > h_I(2) > h_I(3).

      Concretely, on the seed icosahedral graph Γ₀ with mass-quadratic
      Q = δ (identity), the cross profile values

          C(1) =  11/1080
          C(2) = -16/1080
          C(3) = -28/1080

      satisfy the strict ordering C(1) > C(2) > C(3).

  Role:
  M13 is the §7.4 mass-overlap diagnostic ordering.  Together with
  M5 (Green ordering G_1 > G_2 > G_3 in `IcosaGreenFunctionTable.lean`),
  it shows that the same monotone structure appears in two different
  Q-readings (mass-quadratic and Laplacian/Green).  Per the paper §7.4:
  this is "auxiliary diagnostic", not the primary attractive-sign anchor.

  The PRIMARY attractive-sign reading is the source-coupled Green
  reading U_int^on(d) = -G(d) which gives U₁ < U₂ < U₃ (M17 / M5).
  The mass-overlap reading is a secondary diagnostic which happens to
  give the same ordering pattern.

  Important note (§B.4.4):
  M13 is NOT a direct consequence of M5 (G_1 > G_2 > G_3).  The mass
  cross profile C(d) involves both G values AND the icosahedral
  shell-pair counts.  C(d) > C(d+1) is a separate finite-calculation
  fact, not an automatic corollary of the Green ordering.

  Derivation:
  Each C(d) is computed from the Green table and the icosahedral
  shell-pair counts, as recorded in §B.4.4.  This file registers the
  resulting values directly; the shell-pair-count derivation is a
  separate Lean target.

  Firewall:
  - This file does NOT derive C(d) from the icosahedral structure.
  - It does NOT identify the mass-overlap diagnostic with gravity
    energy (per P_axial, §2.3).
  - It records only the literal mass-quadratic cross profile ordering.
-/

import Mathlib

namespace A5Cosmology
namespace MassCrossProfileOrdering

/--
Mass-quadratic cross profile on the seed icosahedral graph Γ₀,
indexed by source separation d ∈ {0, 1, 2, 3}.

Definitionally identical to the `crossProfile` of
`CrossProfileNonvanishingA5.lean`.
-/
def crossProfile : ℕ → ℚ
  | 0 => 53 / 1080
  | 1 => 11 / 1080
  | 2 => -16 / 1080
  | 3 => -28 / 1080
  | _ => 0

/-! ## Layer values (target signature, §B.4.4) -/

theorem crossProfile_one_value : crossProfile 1 = 11 / 1080 := rfl
theorem crossProfile_two_value : crossProfile 2 = -16 / 1080 := rfl
theorem crossProfile_three_value : crossProfile 3 = -28 / 1080 := rfl

/-! ## Pairwise strict ordering -/

/-- M13a: C(1) > C(2). -/
theorem crossProfile_one_gt_two :
    crossProfile 1 > crossProfile 2 := by
  rw [crossProfile_one_value, crossProfile_two_value]
  norm_num

/-- M13b: C(2) > C(3). -/
theorem crossProfile_two_gt_three :
    crossProfile 2 > crossProfile 3 := by
  rw [crossProfile_two_value, crossProfile_three_value]
  norm_num

/-- Transitive ordering: C(1) > C(3). -/
theorem crossProfile_one_gt_three :
    crossProfile 1 > crossProfile 3 :=
  lt_trans crossProfile_two_gt_three crossProfile_one_gt_two

/--
M13 (mass-overlap diagnostic strict ordering):
On the seed icosahedral graph Γ₀ with mass-quadratic reading,

    C(1) > C(2) > C(3).
-/
theorem crossProfile_strict_ordering :
    crossProfile 1 > crossProfile 2 ∧ crossProfile 2 > crossProfile 3 :=
  ⟨crossProfile_one_gt_two, crossProfile_two_gt_three⟩

/--
Three-way ordering form: C(1) > C(2) > C(3) and C(1) > C(3).
-/
theorem crossProfile_three_way_ordering :
    crossProfile 1 > crossProfile 2 ∧
    crossProfile 2 > crossProfile 3 ∧
    crossProfile 1 > crossProfile 3 :=
  ⟨crossProfile_one_gt_two,
   crossProfile_two_gt_three,
   crossProfile_one_gt_three⟩

/--
Sign pattern: C(1) is positive, C(2) and C(3) are negative.
-/
theorem crossProfile_sign_pattern :
    crossProfile 1 > 0 ∧ crossProfile 2 < 0 ∧ crossProfile 3 < 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [crossProfile_one_value]; norm_num
  · rw [crossProfile_two_value]; norm_num
  · rw [crossProfile_three_value]; norm_num

end MassCrossProfileOrdering
end A5Cosmology
