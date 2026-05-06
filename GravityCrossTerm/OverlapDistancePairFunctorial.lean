/-
  OverlapDistancePairFunctorial.lean

  Purpose:
  Formalize M10 of §10.1 (gravity cross-term paper v13):

      The pointwise overlap density Φ_ab(x) = u_a(x) u_b(x) of two
      shell-uniform single-source fields depends only on the distance
      pair (d(x,a), d(x,b)).

  Role:
  M10 is the axial diagnostic anchor of §5.1.  It states the M-layer
  fact that pointwise overlap density Φ_ab is a function of two graph
  distances at the test point x, not of x itself.  This sets up the
  invariant-group reduction of M11 and the central distance-kernel
  localization theorem M20*.

  Firewall:
  - This file does NOT prove that any physical substrate is
    distance-transitive.
  - It does NOT identify Φ_ab with a gravitational energy density.
  - It only states the trivial substitution property under same-distance
    pairs.

  Per the paper's P_axial principle (§2.3), Φ_ab is read as an
  axial-localization diagnostic, not as gravity energy.  The Green-energy
  reading is the primary sign reading and is registered separately.
-/

import Mathlib

namespace A5Cosmology
namespace OverlapDistancePairFunctorial

variable {V : Type*}

/--
A shell-uniform single-source field anchored at vertex a:
   u_a(x) := G(d(x, a))
where G is a finite radial profile and d is a graph-distance function.
-/
def shellField (G : ℕ → ℚ) (d : V → V → ℕ) (a : V) (x : V) : ℚ :=
  G (d x a)

/--
The pointwise overlap density of two shell-uniform fields:
   Φ_ab(x) := u_a(x) · u_b(x).
-/
def overlapDensity (G : ℕ → ℚ) (d : V → V → ℕ) (a b : V) (x : V) : ℚ :=
  shellField G d a x * shellField G d b x

/--
Direct evaluation:  Φ_ab(x) = G(d(x,a)) · G(d(x,b)).
-/
theorem overlapDensity_eq_distance_pair_product
    (G : ℕ → ℚ) (d : V → V → ℕ) (a b x : V) :
    overlapDensity G d a b x = G (d x a) * G (d x b) := by
  unfold overlapDensity shellField
  rfl

/--
M10 (depends-only-on-distance-pair):
If two test points x, y satisfy

    d(x, a) = d(y, a)   and    d(x, b) = d(y, b),

then their overlap densities agree:  Φ_ab(x) = Φ_ab(y).

This is the pure substitution form of M10.  No graph automorphism is
required at this layer.
-/
theorem overlapDensity_depends_only_on_distance_pair
    (G : ℕ → ℚ) (d : V → V → ℕ) (a b x y : V)
    (h_a : d x a = d y a) (h_b : d x b = d y b) :
    overlapDensity G d a b x = overlapDensity G d a b y := by
  unfold overlapDensity shellField
  rw [h_a, h_b]

/--
Strong M10 (factorization through distance pair):
There exists a function φ : ℕ × ℕ → ℚ such that for every test point x,

    Φ_ab(x) = φ(d(x,a), d(x,b)).

Concretely, φ(m, n) := G(m) · G(n).
-/
theorem overlapDensity_factors_through_distance_pair
    (G : ℕ → ℚ) (d : V → V → ℕ) (a b : V) :
    ∃ φ : ℕ × ℕ → ℚ, ∀ x : V,
      overlapDensity G d a b x = φ (d x a, d x b) := by
  refine ⟨fun p => G p.1 * G p.2, fun x => ?_⟩
  show overlapDensity G d a b x = G (d x a) * G (d x b)
  exact overlapDensity_eq_distance_pair_product G d a b x

/--
Single-source corollary:
The shell field u_a(x) depends only on d(x, a).
-/
theorem shellField_depends_only_on_distance
    (G : ℕ → ℚ) (d : V → V → ℕ) (a x y : V)
    (h : d x a = d y a) :
    shellField G d a x = shellField G d a y := by
  unfold shellField
  rw [h]

end OverlapDistancePairFunctorial
end A5Cosmology
