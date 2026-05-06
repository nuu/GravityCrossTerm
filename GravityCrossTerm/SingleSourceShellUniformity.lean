/-
  SingleSourceShellUniformity.lean

  Purpose:
  Formalize M6 of §10.1 (gravity cross-term paper v13):

      single-source shell-uniformity:
      d(x, a) = d(y, a)  ⇒  u_a(x) = u_a(y).

  Role:
  M6 is the §3.3 substrate of the "single source has no preferred
  direction" reading.  It states the M-layer fact that the shell-uniform
  field u_a(x) := G(d(x, a)) takes a unique value on each shell of a.

  Combined with M7 (`SingleSourceStabInvariance.lean`), this makes
  precise the §3.3 claim that single-source fields carry no primitive
  direction.

  Firewall:
  - This file does NOT prove that any physical substrate has Γ₀-type
    Green profile.
  - It does NOT identify u_a with a gravitational potential.
  - It records only the trivial substitution property.

  Note:
  The same content also appears as `shellField_depends_only_on_distance`
  in `OverlapDistancePairFunctorial.lean` (M10).  The two files address
  different §10.1 entries (M6 / M10) and are kept separate per the
  paper's claim-dependency map.
-/

import Mathlib

namespace A5Cosmology
namespace SingleSourceShellUniformity

variable {V : Type*}

/--
Single-source shell-uniform field anchored at vertex a:

    u_a(x) := G(d(x, a))

where G : ℕ → ℚ is a finite radial profile and d : V → V → ℕ is a
graph-distance function.
-/
def shellField (G : ℕ → ℚ) (d : V → V → ℕ) (a : V) (x : V) : ℚ :=
  G (d x a)

/--
M6 (single-source shell-uniformity):
If two test points x, y are at the same graph distance from a, then
u_a(x) = u_a(y).
-/
theorem shellField_uniform_on_shells
    (G : ℕ → ℚ) (d : V → V → ℕ) (a x y : V)
    (h : d x a = d y a) :
    shellField G d a x = shellField G d a y := by
  unfold shellField
  rw [h]

/--
Stronger form: u_a takes the value G(n) at every point of the n-th shell
from a.
-/
theorem shellField_eq_G_on_distance_n
    (G : ℕ → ℚ) (d : V → V → ℕ) (a : V) (n : ℕ) (x : V)
    (h : d x a = n) :
    shellField G d a x = G n := by
  unfold shellField
  rw [h]

/--
Factorization: u_a factors through the distance d(·, a) via a function
ψ : ℕ → ℚ.  Concretely, ψ = G.

This is the "no primitive direction" content: u_a depends on x only
through a single scalar invariant d(x, a), so u_a cannot select a
preferred direction in V.
-/
theorem shellField_factors_through_distance
    (G : ℕ → ℚ) (d : V → V → ℕ) (a : V) :
    ∃ ψ : ℕ → ℚ, ∀ x : V, shellField G d a x = ψ (d x a) := by
  refine ⟨G, ?_⟩
  intro _
  rfl

/--
Constancy on equidistance class:
the relation `d(·, a) = n` defines an equidistance class, and on each
such class the field u_a is constant (equal to G(n)).
-/
theorem shellField_constant_on_equidistance_class
    (G : ℕ → ℚ) (d : V → V → ℕ) (a : V) (n : ℕ) (x y : V)
    (hx : d x a = n) (hy : d y a = n) :
    shellField G d a x = shellField G d a y := by
  apply shellField_uniform_on_shells G d a x y
  rw [hx, hy]

end SingleSourceShellUniformity
end A5Cosmology
