/-
  CrossProfileNonvanishingA5.lean

  Purpose:
  Formalize M21 of §10.1 (gravity cross-term paper v13):

      Cross profile non-vanishing on A₅ icosahedron:
      h_I(d) ≠ 0 for d ∈ {0, 1, 2, 3}.

      Concretely, the mass-quadratic cross profile values

          C(0) =  53/1080
          C(1) =  11/1080
          C(2) = -16/1080
          C(3) = -28/1080

      are all non-zero on the seed icosahedral graph Γ₀.

  Role:
  M21 is a §7.4 diagnostic-support fact.  The mass-overlap diagnostic
  Φ_ab(x) = u_a(x) u_b(x), summed over the substrate, gives the cross
  profile C(d) at distance d.  M21 records that this diagnostic is
  non-trivial at every distance layer of Γ₀, supporting its role as
  an axial-localization diagnostic (per P_axial, §2.3).

  Derivation (§B.4.4 finite calculation):
  Each C(d) is computed as

      C(d) = Σ_{(d_a, d_b)} N(d_a, d_b | d) · G(d_a) · G(d_b)

  using the icosahedral Green table

      G(0) = 7/36, G(1) = 1/90, G(2) = -7/180, G(3) = -1/18

  and the icosahedral shell-pair counts N(d_a, d_b | d).  The
  numerical evaluation gives the four values above.  This file
  registers the values directly; the shell-pair-count derivation is
  a separate Lean target for a future B.4.4 file.

  Firewall:
  - This file does NOT derive C(d) from the icosahedral structure.
  - It does NOT prove that the diagnostic role of Φ_ab is the gravity
    energy reading (per P_axial).
  - It records only the literal non-vanishing fact for the four C(d)
    values claimed by §B.4.4.
-/

import Mathlib

namespace A5Cosmology
namespace CrossProfileNonvanishingA5

/--
Mass-quadratic cross profile on the seed icosahedral graph Γ₀,
indexed by source separation d ∈ {0, 1, 2, 3}.

Outside this range, set to 0 (Γ₀ has diameter 3).
-/
def crossProfile : ℕ → ℚ
  | 0 => 53 / 1080
  | 1 => 11 / 1080
  | 2 => -16 / 1080
  | 3 => -28 / 1080
  | _ => 0

/-! ## Layer values (definitional refl theorems) -/

theorem crossProfile_zero_value : crossProfile 0 = 53 / 1080 := rfl
theorem crossProfile_one_value : crossProfile 1 = 11 / 1080 := rfl
theorem crossProfile_two_value : crossProfile 2 = -16 / 1080 := rfl
theorem crossProfile_three_value : crossProfile 3 = -28 / 1080 := rfl

/-! ## Sign of each layer (used to derive non-vanishing) -/

theorem crossProfile_zero_pos : crossProfile 0 > 0 := by
  rw [crossProfile_zero_value]; norm_num

theorem crossProfile_one_pos : crossProfile 1 > 0 := by
  rw [crossProfile_one_value]; norm_num

theorem crossProfile_two_neg : crossProfile 2 < 0 := by
  rw [crossProfile_two_value]; norm_num

theorem crossProfile_three_neg : crossProfile 3 < 0 := by
  rw [crossProfile_three_value]; norm_num

/-! ## M21: non-vanishing at each layer -/

theorem crossProfile_nonzero_at_zero : crossProfile 0 ≠ 0 :=
  ne_of_gt crossProfile_zero_pos

theorem crossProfile_nonzero_at_one : crossProfile 1 ≠ 0 :=
  ne_of_gt crossProfile_one_pos

theorem crossProfile_nonzero_at_two : crossProfile 2 ≠ 0 :=
  ne_of_lt crossProfile_two_neg

theorem crossProfile_nonzero_at_three : crossProfile 3 ≠ 0 :=
  ne_of_lt crossProfile_three_neg

/--
M21 (cross profile non-vanishing on A₅ icosahedron):
The mass-quadratic cross profile is non-zero at every distance layer
d ∈ {0, 1, 2, 3} of the seed icosahedral graph Γ₀.
-/
theorem crossProfile_nonvanishing_layers :
    crossProfile 0 ≠ 0 ∧ crossProfile 1 ≠ 0 ∧
    crossProfile 2 ≠ 0 ∧ crossProfile 3 ≠ 0 :=
  ⟨crossProfile_nonzero_at_zero,
   crossProfile_nonzero_at_one,
   crossProfile_nonzero_at_two,
   crossProfile_nonzero_at_three⟩

/--
Forall form: for every d in the diameter range {0, 1, 2, 3},
the cross profile is non-zero.
-/
theorem crossProfile_nonzero_on_diameter (d : ℕ) (h : d ≤ 3) :
    crossProfile d ≠ 0 := by
  interval_cases d
  · exact crossProfile_nonzero_at_zero
  · exact crossProfile_nonzero_at_one
  · exact crossProfile_nonzero_at_two
  · exact crossProfile_nonzero_at_three

end CrossProfileNonvanishingA5
end A5Cosmology
