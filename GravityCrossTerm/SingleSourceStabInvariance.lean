/-
  SingleSourceStabInvariance.lean

  Purpose:
  Formalize M7 of §10.1 (gravity cross-term paper v13):

      single-source Stab({a})-invariance:
      For any distance-preserving automorphism σ with σ(a) = a,
      and for every x in V,

          u_a(σ x) = u_a(x).

  Role:
  M7 strengthens M6 (`SingleSourceShellUniformity.lean`) by replacing
  the pointwise distance condition `d(x,a) = d(y,a)` with the structural
  symmetry condition "σ ∈ Stab({a})".  This is the §3.3 invariant-group
  refinement.

  Combined with M6, this gives the full §3.3 grammatical content:
  the single-source field has no primitive direction because
  (i) it is constant on shells (M6), and
  (ii) its symmetry group strictly contains the automorphism group
       fixing a (M7).

  Firewall:
  - This file does NOT prove that any specific graph (e.g. Γ₀ icosahedron)
    has a non-trivial automorphism group.
  - It does NOT prove any uniqueness of the substrate.
  - It records only the abstract M-layer equivariance property.

  Abstraction choice:
  We model "graph automorphism" abstractly as a `DistanceAut`: a
  bijection σ : V ≃ V together with the property that d is preserved.
  This avoids dependence on `SimpleGraph` and keeps the file applicable
  to any distance-equipped finite set.
-/

import Mathlib

namespace A5Cosmology
namespace SingleSourceStabInvariance

variable {V : Type*}

/--
M-layer abstraction of "graph automorphism":
a bijection σ : V → V (encoded as an `Equiv`) that preserves the
distance function d.
-/
structure DistanceAut (d : V → V → ℕ) where
  toEquiv : V ≃ V
  dist_preserving : ∀ x y : V, d (toEquiv x) (toEquiv y) = d x y

/--
The Stab({a}) predicate: σ fixes the vertex a.
-/
def InStabSingleton (a : V) (σ : V ≃ V) : Prop := σ a = a

/--
Single-source shell-uniform field anchored at vertex a:
   u_a(x) := G(d(x, a)).
-/
def shellField (G : ℕ → ℚ) (d : V → V → ℕ) (a : V) (x : V) : ℚ :=
  G (d x a)

/--
Helper: under any distance-preserving automorphism σ that fixes a,
the distance d(·, a) is invariant: d(σ x, a) = d(x, a).
-/
theorem distance_invariant_under_stab_singleton
    {d : V → V → ℕ} (σ : DistanceAut d) (a x : V)
    (h_fix : σ.toEquiv a = a) :
    d (σ.toEquiv x) a = d x a := by
  have h_pres := σ.dist_preserving x a
  -- h_pres : d (σ x) (σ a) = d x a
  rw [h_fix] at h_pres
  -- h_pres : d (σ x) a = d x a
  exact h_pres

/--
M7 (Stab({a})-invariance of the single-source field):
If σ is a distance-preserving automorphism fixing a, then for every x,

    u_a(σ x) = u_a(x).
-/
theorem shellField_invariant_under_stab_singleton
    (G : ℕ → ℚ) {d : V → V → ℕ} (a x : V)
    (σ : DistanceAut d) (h_fix : InStabSingleton a σ.toEquiv) :
    shellField G d a (σ.toEquiv x) = shellField G d a x := by
  unfold shellField
  rw [distance_invariant_under_stab_singleton σ a x h_fix]

/--
Functional form: as a function of x, u_a is invariant under
precomposition with σ ∈ Stab({a}).
-/
theorem shellField_invariant_as_function
    (G : ℕ → ℚ) {d : V → V → ℕ} (a : V)
    (σ : DistanceAut d) (h_fix : InStabSingleton a σ.toEquiv) :
    (fun x => shellField G d a (σ.toEquiv x)) = shellField G d a := by
  funext x
  exact shellField_invariant_under_stab_singleton G a x σ h_fix

/--
Identity case: the identity automorphism trivially fixes every vertex.
This sanity-checks the definition.
-/
def idDistanceAut (d : V → V → ℕ) : DistanceAut d where
  toEquiv := Equiv.refl V
  dist_preserving := fun _ _ => rfl

theorem idDistanceAut_in_stab_singleton (d : V → V → ℕ) (a : V) :
    InStabSingleton a (idDistanceAut d).toEquiv := by
  unfold InStabSingleton idDistanceAut
  rfl

end SingleSourceStabInvariance
end A5Cosmology
