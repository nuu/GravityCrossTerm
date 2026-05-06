/-
  PolarizationBookkeepingGeneralQ.lean

  Purpose:
  Formalize M8 of §10.1 (gravity cross-term paper v13) in the general
  symmetric Q version:

      For a symmetric bilinear form Q : V → V → ℚ and fields u, v : V → ℚ,
      the doubled Q-energy E2_Q(u) := Σ_{x,y} u(x) Q(x,y) u(y) satisfies

          E2_Q(u + v) - E2_Q(u) - E2_Q(v) = 2 ⟨u, Q v⟩.

  Role:
  This generalizes `interaction_excess2_eq_two_cross` (Q = δ, mass quadratic)
  in `MinimalDirectionSign.lean` to an arbitrary symmetric Q.  It is the
  bookkeeping lemma feeding the distance-kernel localization theorem M20*
  in §4.4 of the paper.

  This is NOT the central novelty of the paper.  It is the preliminary
  identity by which source-pair-dependent terms are isolated; the
  carrier-scope claim sits in M23 / `MinimalDirectionSign.lean`, and the
  central M-layer claim sits in M20*.

  Firewall:
  - This file does not pick a physical Q.
  - It does not prove that any particular Q describes gravity.
  - It only states the symmetric-Q polarization identity over ℚ.
-/

import Mathlib

open Finset
open scoped BigOperators

namespace A5Cosmology
namespace PolarizationBookkeepingGeneralQ

variable {V : Type*} [Fintype V]

/--
Symmetry of a bilinear coefficient Q : V → V → ℚ.
This is the discrete analogue of `Q = Qᵀ`.
-/
def IsSym (Q : V → V → ℚ) : Prop :=
  ∀ x y : V, Q x y = Q y x

/-- Doubled Q-quadratic energy: E2_Q(u) = Σ_{x,y} u(x) · Q(x,y) · u(y). -/
def QEnergy2 (Q : V → V → ℚ) (u : V → ℚ) : ℚ :=
  ∑ x, ∑ y, u x * Q x y * u y

/-- Q-cross term: ⟨u, Q v⟩ = Σ_{x,y} u(x) · Q(x,y) · v(y). -/
def QCross (Q : V → V → ℚ) (u v : V → ℚ) : ℚ :=
  ∑ x, ∑ y, u x * Q x y * v y

/-- Doubled Q-interaction excess (linear-response form). -/
def QInteractionExcess2 (Q : V → V → ℚ) (u v : V → ℚ) : ℚ :=
  QEnergy2 Q (fun x => u x + v x) - QEnergy2 Q u - QEnergy2 Q v

/--
Helper: pointwise expansion of (u+v)·Q·(u+v) into four bilinear pieces.
Stated as an algebraic identity in ℚ.
-/
private theorem pointwise_expand
    (Q : V → V → ℚ) (u v : V → ℚ) (x y : V) :
    (u x + v x) * Q x y * (u y + v y)
      = u x * Q x y * u y + u x * Q x y * v y
      + v x * Q x y * u y + v x * Q x y * v y := by
  ring

/--
Helper: under Q symmetry, the v-Q-u sum equals the u-Q-v sum.
-/
private theorem sum_swap_via_symmetry
    (Q : V → V → ℚ) (hQ : IsSym Q) (u v : V → ℚ) :
    (∑ x, ∑ y, v x * Q x y * u y)
      = (∑ x, ∑ y, u x * Q x y * v y) := by
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [hQ b a]
  ring

/--
M8 (general symmetric Q):
For a symmetric bilinear form Q on a finite set V, the doubled
interaction excess equals twice the Q-cross term.
-/
theorem polarization_bookkeeping_general_Q
    (Q : V → V → ℚ) (hQ : IsSym Q) (u v : V → ℚ) :
    QInteractionExcess2 Q u v = 2 * QCross Q u v := by
  unfold QInteractionExcess2 QEnergy2 QCross
  -- Step 1: expand the joint quadratic into four bilinear blocks.
  have h_expand :
      (∑ x, ∑ y, (u x + v x) * Q x y * (u y + v y))
        = (∑ x, ∑ y, u x * Q x y * u y)
        + (∑ x, ∑ y, u x * Q x y * v y)
        + (∑ x, ∑ y, v x * Q x y * u y)
        + (∑ x, ∑ y, v x * Q x y * v y) := by
    calc
      (∑ x, ∑ y, (u x + v x) * Q x y * (u y + v y))
          = ∑ x, ∑ y, (u x * Q x y * u y + u x * Q x y * v y
                       + v x * Q x y * u y + v x * Q x y * v y) := by
                apply Finset.sum_congr rfl
                intro x _
                apply Finset.sum_congr rfl
                intro y _
                exact pointwise_expand Q u v x y
      _   = ∑ x, ((∑ y, u x * Q x y * u y)
                  + (∑ y, u x * Q x y * v y)
                  + (∑ y, v x * Q x y * u y)
                  + (∑ y, v x * Q x y * v y)) := by
                apply Finset.sum_congr rfl
                intro x _
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
                    Finset.sum_add_distrib]
      _   = (∑ x, ∑ y, u x * Q x y * u y)
            + (∑ x, ∑ y, u x * Q x y * v y)
            + (∑ x, ∑ y, v x * Q x y * u y)
            + (∑ x, ∑ y, v x * Q x y * v y) := by
                rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
                    Finset.sum_add_distrib]
  -- Step 2: by Q symmetry, v-Q-u sum = u-Q-v sum.
  have h_sym : (∑ x, ∑ y, v x * Q x y * u y)
                 = (∑ x, ∑ y, u x * Q x y * v y) :=
    sum_swap_via_symmetry Q hQ u v
  -- Step 3: combine.
  rw [h_expand, h_sym]
  ring

/--
Identity bilinear form: Q(x,y) = δ(x,y).  Symmetric.
-/
def kroneckerQ [DecidableEq V] : V → V → ℚ :=
  fun x y => if x = y then 1 else 0

theorem kroneckerQ_isSym [DecidableEq V] :
    IsSym (kroneckerQ (V := V)) := by
  intro x y
  unfold kroneckerQ
  by_cases h : x = y
  · subst h; rfl
  · have h' : ¬ (y = x) := fun heq => h heq.symm
    rw [if_neg h, if_neg h']

/--
Specialization to the mass-quadratic case Q = δ:
the doubled interaction excess is twice the mass cross term.
This recovers `interaction_excess2_eq_two_cross` from
`MinimalDirectionSign.lean`.
-/
theorem polarization_bookkeeping_kronecker
    [DecidableEq V] (u v : V → ℚ) :
    QInteractionExcess2 (kroneckerQ (V := V)) u v
      = 2 * QCross (kroneckerQ (V := V)) u v :=
  polarization_bookkeeping_general_Q
    (kroneckerQ (V := V)) kroneckerQ_isSym u v

end PolarizationBookkeepingGeneralQ
end A5Cosmology
