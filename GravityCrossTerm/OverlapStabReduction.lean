/-
  OverlapStabReduction.lean

  Purpose:
  Formalize M11 of §10.1 (gravity cross-term paper v13):

      Overlap-density invariant-group reduction:
        * For labeled source pair (a, b):
            Φ_ab is invariant under Stab(a, b) := Stab({a}) ∩ Stab({b})
                                          (pointwise stabilizer).
        * For unlabeled source pair {a, b}:
            Φ_ab is invariant under Stab({a, b})
                                          (set stabilizer).

  Role:
  M11 is the §5.2 invariant-group reduction theorem.  Together with M10
  (the depends-only-on-distance-pair statement of
  `OverlapDistancePairFunctorial.lean`) and M7
  (`SingleSourceStabInvariance.lean`), it characterizes the symmetry
  type of the pointwise overlap density Φ_ab(x) = u_a(x) u_b(x).

  Specifically, Φ_ab is NOT shell-uniform around a or around b
  individually; its invariant group is the smaller stabilizer that
  preserves the source pair.  This is the precise §5.2 sense in which
  "the invariant group reduces from one-center to two-center axial".

  Firewall:
  - This file does NOT prove that the substrate has a non-trivial
    Stab(a, b) or Stab({a, b}).
  - It does NOT identify Φ_ab with a gravitational energy density (per
    P_axial, §2.3).
  - It records only the abstract M-layer equivariance properties.
-/

import Mathlib

namespace A5Cosmology
namespace OverlapStabReduction

variable {V : Type*}

/--
Distance-preserving automorphism (M-layer abstraction of graph
automorphism).  Re-declared here for self-containedness.
-/
structure DistanceAut (d : V → V → ℕ) where
  toEquiv : V ≃ V
  dist_preserving : ∀ x y : V, d (toEquiv x) (toEquiv y) = d x y

/-- Single-source shell-uniform field. -/
def shellField (G : ℕ → ℚ) (d : V → V → ℕ) (a : V) (x : V) : ℚ :=
  G (d x a)

/-- Pointwise overlap density:  Φ_ab(x) := u_a(x) · u_b(x). -/
def overlapDensity (G : ℕ → ℚ) (d : V → V → ℕ) (a b : V) (x : V) : ℚ :=
  shellField G d a x * shellField G d b x

/--
Pointwise stabilizer of (a, b): σ fixes both a and b.
-/
def InStabPair (a b : V) (σ : V ≃ V) : Prop :=
  σ a = a ∧ σ b = b

/--
Set stabilizer of {a, b}: σ permutes the set {a, b}, i.e. either fixes
both or swaps them.
-/
def InStabSet (a b : V) (σ : V ≃ V) : Prop :=
  (σ a = a ∧ σ b = b) ∨ (σ a = b ∧ σ b = a)

/--
Helper: distance to a fixed point is invariant.
-/
theorem distance_invariant_at_fixed_point
    {d : V → V → ℕ} (σ : DistanceAut d) (a x : V)
    (h_fix : σ.toEquiv a = a) :
    d (σ.toEquiv x) a = d x a := by
  have h_pres := σ.dist_preserving x a
  rw [h_fix] at h_pres
  exact h_pres

/--
Helper: shell-field invariance at a fixed point.
-/
theorem shellField_invariant_at_fixed_point
    (G : ℕ → ℚ) {d : V → V → ℕ} (a x : V)
    (σ : DistanceAut d) (h_fix : σ.toEquiv a = a) :
    shellField G d a (σ.toEquiv x) = shellField G d a x := by
  unfold shellField
  rw [distance_invariant_at_fixed_point σ a x h_fix]

/--
Helper: under σ that swaps a ↔ b (σ a = b and σ b = a), the shell field
based at a transforms into the shell field based at b.

Concretely: u_a(σ x) = u_b(x).

Proof key: d(σ x, a) = d(σ x, σ b) = d(x, b) by distance preservation.
-/
theorem shellField_swap_under_swap_aut
    (G : ℕ → ℚ) {d : V → V → ℕ} (a b x : V)
    (σ : DistanceAut d) (h_ab : σ.toEquiv a = b) (h_ba : σ.toEquiv b = a) :
    shellField G d a (σ.toEquiv x) = shellField G d b x := by
  unfold shellField
  -- Goal: G (d (σ x) a) = G (d x b)
  have h_dist : d (σ.toEquiv x) a = d x b := by
    have h_pres := σ.dist_preserving x b
    -- h_pres : d (σ x) (σ b) = d x b
    rw [h_ba] at h_pres
    -- h_pres : d (σ x) a = d x b
    exact h_pres
  rw [h_dist]

/--
M11 (pointwise stabilizer invariance, labeled source pair):
If σ fixes both a and b (σ ∈ Stab(a, b) pointwise), then Φ_ab is
invariant under σ.
-/
theorem overlapDensity_invariant_under_stab_pair
    (G : ℕ → ℚ) {d : V → V → ℕ} (a b : V)
    (σ : DistanceAut d) (h : InStabPair a b σ.toEquiv)
    (x : V) :
    overlapDensity G d a b (σ.toEquiv x) = overlapDensity G d a b x := by
  unfold overlapDensity
  obtain ⟨h_a, h_b⟩ := h
  rw [shellField_invariant_at_fixed_point G a x σ h_a]
  rw [shellField_invariant_at_fixed_point G b x σ h_b]

/--
M11 (set stabilizer invariance, unlabeled source pair):
If σ permutes the set {a, b} (σ ∈ Stab({a, b}) for the SET stabilizer),
then Φ_ab is invariant under σ.

This corresponds to the "unlabeled source pair" reading in §5.2.
The two cases (σ fixes both / σ swaps a and b) yield the same
invariance because Φ_ab is symmetric in a and b at the multiplicative
level: u_a(x) · u_b(x) = u_b(x) · u_a(x).
-/
theorem overlapDensity_invariant_under_stab_set
    (G : ℕ → ℚ) {d : V → V → ℕ} (a b : V)
    (σ : DistanceAut d) (h : InStabSet a b σ.toEquiv)
    (x : V) :
    overlapDensity G d a b (σ.toEquiv x) = overlapDensity G d a b x := by
  rcases h with ⟨h_a, h_b⟩ | ⟨h_ab, h_ba⟩
  · -- Case 1: σ fixes both a and b.
    exact overlapDensity_invariant_under_stab_pair G a b σ ⟨h_a, h_b⟩ x
  · -- Case 2: σ swaps a and b.
    unfold overlapDensity
    rw [shellField_swap_under_swap_aut G a b x σ h_ab h_ba]
    rw [shellField_swap_under_swap_aut G b a x σ h_ba h_ab]
    ring

/--
Hierarchy: Stab(a, b) (pointwise) ⊆ Stab({a, b}) (set).
Every pointwise stabilizer element is also a set stabilizer element.
-/
theorem stab_pair_subset_stab_set
    (a b : V) (σ : V ≃ V) (h : InStabPair a b σ) :
    InStabSet a b σ := by
  exact Or.inl h

/--
Symmetry of overlap density in (a, b):
Φ_ab = Φ_ba pointwise.  This is the multiplicative symmetry that
underlies the set-stabilizer invariance.
-/
theorem overlapDensity_symm_in_args
    (G : ℕ → ℚ) (d : V → V → ℕ) (a b x : V) :
    overlapDensity G d a b x = overlapDensity G d b a x := by
  unfold overlapDensity
  ring

end OverlapStabReduction
end A5Cosmology
