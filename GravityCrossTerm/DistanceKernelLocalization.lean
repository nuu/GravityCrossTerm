/-
  DistanceKernelLocalization.lean

  Purpose:
  Formalize three closely-coupled M-claims of §10.1 (gravity cross-term
  paper v13):

    M20* (central theorem, §1.2.1, §4.4):
      Distance-kernel localization.
      Under distance-transitivity of the substrate and Q-equivariance
      under all distance-preserving automorphisms, the source-pair
      bilinear

          B_Q(a, b) := ⟨u_a, Q u_b⟩

      depends only on d(a, b).  Equivalently:

          d(a, b) = d(a', b')  ⇒  B_Q(a, b) = B_Q(a', b').

    M20a (corollary, §4.5):
      Self-energy independence.
      The self-energy B_Q(a, a) does not depend on a.

    M12 (corollary, §4.6):
      Cross-distance kernel.
      Under symmetric Q + distance-kernel localization, the doubled
      Q-interaction excess

          I_Q(u_a, u_b) := E_Q(u_a + u_b) - E_Q(u_a) - E_Q(u_b)

      satisfies

          d(a, b) = d(a', b')  ⇒  I_Q(u_a, u_b) = I_Q(u_a', u_b').

  Role:
  M20* is the clean M-layer core of the paper.  The carrier mechanism
  is anchored not in "we chose a grammar that left only the cross
  term", but in the symmetry fact that finite vertex/distance
  transitivity compresses source-pair dependence into a function of
  d(a, b).  M20a (self-energy is constant) and M12 (interaction
  excess is a cross distance kernel) follow as direct corollaries.

  Firewall:
  - This file does NOT prove that any particular substrate (e.g. Γ₀)
    is distance-transitive.
  - It does NOT prove that any particular Q is equivariant under
    Aut(substrate).
  - It does NOT supply a physical reading of B_Q (that lies in
    P_grav / P_axial / model-M).
  - It records only the abstract structural fact about how finite
    symmetry compresses source-pair bilinear quantities.

  Note:
  These three M-claims are formulated as one file because M20a and
  M12 are short corollaries of M20*; the full machinery (DistanceAut,
  QEquivariant, distance-transitivity, equivariant shell field) is
  shared among them.  In §10.1 they are listed as separate entries
  to clarify the dependency map.
-/

import Mathlib

open Finset
open scoped BigOperators

namespace A5Cosmology
namespace DistanceKernelLocalization

variable {V : Type*} [Fintype V]

/-! ## §1.  Substrate setup -/

/--
M-layer abstraction of "graph automorphism": a bijection σ : V → V
(encoded as `V ≃ V`) preserving the distance function d.
-/
structure DistanceAut (d : V → V → ℕ) where
  toEquiv : V ≃ V
  dist_preserving : ∀ x y : V, d (toEquiv x) (toEquiv y) = d x y

/-- A bilinear coefficient form Q : V → V → ℚ. -/
abbrev BilinForm (V : Type*) := V → V → ℚ

/--
Q is equivariant under a specific automorphism σ if the bilinear
coefficients are preserved:  Q(σ x, σ y) = Q(x, y).
-/
def QEquivariant (Q : BilinForm V) {d : V → V → ℕ} (σ : DistanceAut d) : Prop :=
  ∀ x y : V, Q (σ.toEquiv x) (σ.toEquiv y) = Q x y

/--
Substrate-level Q-equivariance: Q is invariant under EVERY
distance-preserving automorphism of d.
-/
def QFullyEquivariant (Q : BilinForm V) (d : V → V → ℕ) : Prop :=
  ∀ σ : DistanceAut d, QEquivariant Q σ

/--
Distance-transitivity of the substrate:
for every pair of vertex pairs (a, b), (a', b') with d(a, b) = d(a', b'),
there exists a distance automorphism σ with σ(a) = a' and σ(b) = b'.
-/
def IsDistanceTransitive (d : V → V → ℕ) : Prop :=
  ∀ a b a' b' : V, d a b = d a' b' →
    ∃ σ : DistanceAut d, σ.toEquiv a = a' ∧ σ.toEquiv b = b'

/-- Single-source shell-uniform field anchored at a:  u_a(x) := G(d(x, a)). -/
def shellField (G : ℕ → ℚ) (d : V → V → ℕ) (a x : V) : ℚ :=
  G (d x a)

/-- Q-pairing:  ⟨u, Q v⟩ := Σ_{x,y} u(x) · Q(x, y) · v(y). -/
def QPairing (Q : BilinForm V) (u v : V → ℚ) : ℚ :=
  ∑ x, ∑ y, u x * Q x y * v y

/-- Source-pair bilinear:  B_Q(a, b) := ⟨u_a, Q u_b⟩. -/
def sourcePairBilin
    (G : ℕ → ℚ) (d : V → V → ℕ) (Q : BilinForm V) (a b : V) : ℚ :=
  QPairing Q (shellField G d a) (shellField G d b)

/--
Equivariance of shell-uniform fields under distance-preserving auts:
   u_{σ a} (σ x) = u_a (x).
-/
theorem shellField_equivariant
    (G : ℕ → ℚ) {d : V → V → ℕ} (σ : DistanceAut d) (a x : V) :
    shellField G d (σ.toEquiv a) (σ.toEquiv x) = shellField G d a x := by
  unfold shellField
  exact congrArg G (σ.dist_preserving x a)

/-! ## §2.  M20*: distance-kernel localization -/

/--
Under any single Q-equivariant DistanceAut σ, the source-pair
bilinear is preserved when both source vertices are moved by σ:

    B_Q(σ a, σ b) = B_Q(a, b).

This is the substrate-level invariance that drives M20*.
The proof is a double change of variables on the QPairing sum,
using shell-field equivariance and Q-equivariance pointwise.
-/
theorem sourcePairBilin_invariant_under_aut
    (G : ℕ → ℚ) {d : V → V → ℕ} (Q : BilinForm V)
    (σ : DistanceAut d) (h_Q : QEquivariant Q σ)
    (a b : V) :
    sourcePairBilin G d Q (σ.toEquiv a) (σ.toEquiv b)
      = sourcePairBilin G d Q a b := by
  unfold sourcePairBilin QPairing
  -- Step 1: outer change of variables (x → σ x').
  have h_outer :
      (∑ x : V, ∑ y : V,
          shellField G d (σ.toEquiv a) x * Q x y * shellField G d (σ.toEquiv b) y)
      = ∑ x' : V, ∑ y : V,
          shellField G d (σ.toEquiv a) (σ.toEquiv x')
            * Q (σ.toEquiv x') y
            * shellField G d (σ.toEquiv b) y :=
    (Equiv.sum_comp σ.toEquiv
        (fun x => ∑ y, shellField G d (σ.toEquiv a) x * Q x y
                       * shellField G d (σ.toEquiv b) y)).symm
  -- Step 2: inner change of variables (y → σ y').
  have h_inner : ∀ x' : V,
      (∑ y : V,
          shellField G d (σ.toEquiv a) (σ.toEquiv x')
            * Q (σ.toEquiv x') y
            * shellField G d (σ.toEquiv b) y)
      = ∑ y' : V,
          shellField G d (σ.toEquiv a) (σ.toEquiv x')
            * Q (σ.toEquiv x') (σ.toEquiv y')
            * shellField G d (σ.toEquiv b) (σ.toEquiv y') := by
    intro x'
    exact (Equiv.sum_comp σ.toEquiv
        (fun y => shellField G d (σ.toEquiv a) (σ.toEquiv x')
                  * Q (σ.toEquiv x') y
                  * shellField G d (σ.toEquiv b) y)).symm
  -- Combine.
  rw [h_outer]
  apply Finset.sum_congr rfl
  intro x' _
  rw [h_inner x']
  apply Finset.sum_congr rfl
  intro y' _
  -- Pointwise equivariance.
  rw [shellField_equivariant G σ a x', h_Q x' y', shellField_equivariant G σ b y']

/--
M20* (distance-kernel localization theorem):
Under distance-transitivity of the substrate and full Q-equivariance,
the source-pair bilinear B_Q(a, b) depends only on d(a, b).

Concretely: if d(a, b) = d(a', b'), then B_Q(a, b) = B_Q(a', b').
-/
theorem distance_kernel_localization
    (G : ℕ → ℚ) (d : V → V → ℕ) (Q : BilinForm V)
    (h_dt : IsDistanceTransitive d)
    (h_Q : QFullyEquivariant Q d)
    (a b a' b' : V) (h_dist : d a b = d a' b') :
    sourcePairBilin G d Q a b = sourcePairBilin G d Q a' b' := by
  -- Distance-transitivity gives σ with σ(a) = a', σ(b) = b'.
  obtain ⟨σ, h_a, h_b⟩ := h_dt a b a' b' h_dist
  -- σ is a Q-equivariant DistanceAut, so B_Q(σ a, σ b) = B_Q(a, b).
  have h_inv :
      sourcePairBilin G d Q (σ.toEquiv a) (σ.toEquiv b)
        = sourcePairBilin G d Q a b :=
    sourcePairBilin_invariant_under_aut G Q σ (h_Q σ) a b
  -- Substitute σ(a) = a' and σ(b) = b'.
  rw [h_a, h_b] at h_inv
  exact h_inv.symm

/--
Existence form of the distance kernel:
there exists a function h : ℕ → ℚ such that B_Q(a, b) = h(d(a, b))
for every pair (a, b).
-/
theorem exists_distance_kernel
    (G : ℕ → ℚ) (d : V → V → ℕ) (Q : BilinForm V)
    (h_dt : IsDistanceTransitive d)
    (h_Q : QFullyEquivariant Q d) :
    ∃ h : ℕ → ℚ, ∀ a b : V, sourcePairBilin G d Q a b = h (d a b) := by
  classical
  refine ⟨fun n =>
    if h_n : ∃ p : V × V, d p.1 p.2 = n then
      sourcePairBilin G d Q (Classical.choose h_n).1 (Classical.choose h_n).2
    else 0, ?_⟩
  intro a b
  have h_exists : ∃ p : V × V, d p.1 p.2 = d a b := ⟨(a, b), rfl⟩
  show sourcePairBilin G d Q a b = (
    if h_n : ∃ p : V × V, d p.1 p.2 = d a b then
      sourcePairBilin G d Q (Classical.choose h_n).1 (Classical.choose h_n).2
    else 0)
  rw [dif_pos h_exists]
  apply distance_kernel_localization G d Q h_dt h_Q
  exact (Classical.choose_spec h_exists).symm

/-! ## §3.  M20a: self-energy independence -/

/--
M20a (self-energy independence):
For any two vertices a, a', the self-energy B_Q(a, a) equals
B_Q(a', a').  This is a one-line corollary of M20* together with
reflexivity of d (i.e., d(a, a) = 0 for all a).
-/
theorem self_energy_independence
    (G : ℕ → ℚ) (d : V → V → ℕ) (Q : BilinForm V)
    (h_dt : IsDistanceTransitive d)
    (h_Q : QFullyEquivariant Q d)
    (h_refl : ∀ a : V, d a a = 0)
    (a a' : V) :
    sourcePairBilin G d Q a a = sourcePairBilin G d Q a' a' := by
  apply distance_kernel_localization G d Q h_dt h_Q
  rw [h_refl a, h_refl a']

/--
Stronger form: the self-energy is a constant function of a.
-/
theorem self_energy_constant
    (G : ℕ → ℚ) (d : V → V → ℕ) (Q : BilinForm V)
    (h_dt : IsDistanceTransitive d)
    (h_Q : QFullyEquivariant Q d)
    (h_refl : ∀ a : V, d a a = 0) :
    ∀ a a' : V,
      sourcePairBilin G d Q a a = sourcePairBilin G d Q a' a' :=
  self_energy_independence G d Q h_dt h_Q h_refl

/-! ## §4.  M12: cross-distance kernel (general symmetric Q) -/

/-- Symmetry of a bilinear coefficient. -/
def IsSym (Q : BilinForm V) : Prop :=
  ∀ x y : V, Q x y = Q y x

/-- Doubled Q-quadratic energy:  E2_Q(u) := Σ_{x,y} u(x) · Q(x, y) · u(y). -/
def QEnergy2 (Q : BilinForm V) (u : V → ℚ) : ℚ :=
  ∑ x, ∑ y, u x * Q x y * u y

/-- Doubled Q-interaction excess. -/
def QInteractionExcess2 (Q : BilinForm V) (u v : V → ℚ) : ℚ :=
  QEnergy2 Q (fun x => u x + v x) - QEnergy2 Q u - QEnergy2 Q v

/--
Helper (replica of M8 for shell fields):
For symmetric Q, the doubled Q-interaction excess of two shell fields
equals twice the source-pair bilinear:

    I_Q(u_a, u_b) = 2 B_Q(a, b).
-/
theorem polarization_for_shell_fields
    (G : ℕ → ℚ) (d : V → V → ℕ) (Q : BilinForm V) (hQ_sym : IsSym Q)
    (a b : V) :
    QInteractionExcess2 Q (shellField G d a) (shellField G d b)
      = 2 * sourcePairBilin G d Q a b := by
  unfold QInteractionExcess2 QEnergy2 sourcePairBilin QPairing
  -- Expand (u_a + u_b) · Q · (u_a + u_b) into four bilinear blocks.
  have h_expand :
      (∑ x, ∑ y, (shellField G d a x + shellField G d b x) * Q x y
                  * (shellField G d a y + shellField G d b y))
        = (∑ x, ∑ y, shellField G d a x * Q x y * shellField G d a y)
          + (∑ x, ∑ y, shellField G d a x * Q x y * shellField G d b y)
          + (∑ x, ∑ y, shellField G d b x * Q x y * shellField G d a y)
          + (∑ x, ∑ y, shellField G d b x * Q x y * shellField G d b y) := by
    calc
      (∑ x, ∑ y, (shellField G d a x + shellField G d b x) * Q x y
                  * (shellField G d a y + shellField G d b y))
          = ∑ x, ∑ y,
              (shellField G d a x * Q x y * shellField G d a y
                + shellField G d a x * Q x y * shellField G d b y
                + shellField G d b x * Q x y * shellField G d a y
                + shellField G d b x * Q x y * shellField G d b y) := by
                apply Finset.sum_congr rfl; intro x _
                apply Finset.sum_congr rfl; intro y _
                ring
      _   = ∑ x, ((∑ y, shellField G d a x * Q x y * shellField G d a y)
                  + (∑ y, shellField G d a x * Q x y * shellField G d b y)
                  + (∑ y, shellField G d b x * Q x y * shellField G d a y)
                  + (∑ y, shellField G d b x * Q x y * shellField G d b y)) := by
                apply Finset.sum_congr rfl; intro x _
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
                    Finset.sum_add_distrib]
      _   = (∑ x, ∑ y, shellField G d a x * Q x y * shellField G d a y)
            + (∑ x, ∑ y, shellField G d a x * Q x y * shellField G d b y)
            + (∑ x, ∑ y, shellField G d b x * Q x y * shellField G d a y)
            + (∑ x, ∑ y, shellField G d b x * Q x y * shellField G d b y) := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
                    Finset.sum_add_distrib]
  -- By symmetry of Q, the b-Q-a sum equals the a-Q-b sum.
  have h_sym :
      (∑ x, ∑ y, shellField G d b x * Q x y * shellField G d a y)
        = (∑ x, ∑ y, shellField G d a x * Q x y * shellField G d b y) := by
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a₁ _
    apply Finset.sum_congr rfl; intro b₁ _
    rw [hQ_sym b₁ a₁]
    ring
  rw [h_expand, h_sym]
  ring

/--
M12 (cross-distance kernel):
For symmetric Q under distance-transitivity and Q-equivariance, the
doubled Q-interaction excess of two shell fields depends only on
d(a, b).

If d(a, b) = d(a', b'), then I_Q(u_a, u_b) = I_Q(u_a', u_b').
-/
theorem cross_distance_kernel
    (G : ℕ → ℚ) (d : V → V → ℕ) (Q : BilinForm V)
    (hQ_sym : IsSym Q)
    (h_dt : IsDistanceTransitive d)
    (h_Q : QFullyEquivariant Q d)
    (a b a' b' : V) (h_dist : d a b = d a' b') :
    QInteractionExcess2 Q (shellField G d a) (shellField G d b)
      = QInteractionExcess2 Q (shellField G d a') (shellField G d b') := by
  rw [polarization_for_shell_fields G d Q hQ_sym a b]
  rw [polarization_for_shell_fields G d Q hQ_sym a' b']
  rw [distance_kernel_localization G d Q h_dt h_Q a b a' b' h_dist]

/--
Existence form of the cross distance kernel:
there exists h : ℕ → ℚ such that I_Q(u_a, u_b) = 2 · h(d(a, b)).
-/
theorem exists_cross_distance_kernel
    (G : ℕ → ℚ) (d : V → V → ℕ) (Q : BilinForm V)
    (hQ_sym : IsSym Q)
    (h_dt : IsDistanceTransitive d)
    (h_Q : QFullyEquivariant Q d) :
    ∃ h : ℕ → ℚ, ∀ a b : V,
      QInteractionExcess2 Q (shellField G d a) (shellField G d b)
        = 2 * h (d a b) := by
  obtain ⟨h, h_spec⟩ := exists_distance_kernel G d Q h_dt h_Q
  refine ⟨h, ?_⟩
  intro a b
  rw [polarization_for_shell_fields G d Q hQ_sym a b]
  rw [h_spec a b]

end DistanceKernelLocalization
end A5Cosmology
