/-
  ShellCountSquareAnsatzFirewall.lean

  Purpose:
  Formalize M15 of §10.1 (gravity cross-term paper v13):

      The icosahedral shell counts (N₀, N₁, N₂, N₃) = (1, 5, 5, 1)
      do NOT equal the (n+1)² profile (1, 4, 9, 16).

  Role:
  M15 is the inverse-square firewall of §8.1.  Literal shell-count
  parametrization on the seed icosahedron does NOT realize the
  W_n = (n+1)² ansatz of the downstream B₁ bridge.  The B₁ ansatz
  must therefore be supplied as a separate downstream bridge, not as
  a finite seed identity.

  Firewall:
  - This file does not prove that (n+1)² is impossible at any coarser scale.
  - It does not derive the inverse-square Newton law.
  - It records only the literal layer-1 shell-count inequality on Γ₀.
-/

import Mathlib

namespace A5Cosmology
namespace ShellCountSquareAnsatzFirewall

/-- Icosahedral shell counts from a base vertex on Γ₀: (1, 5, 5, 1). -/
def icosaShellCount : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | 2 => 5
  | 3 => 1
  | _ => 0

/-- The downstream B₁ ansatz profile W_n = (n+1)². -/
def squareShellAnsatz (n : ℕ) : ℕ := (n + 1) ^ 2

/-- Layer-0: actual shell count is 1. -/
theorem icosa_shell_count_layer0 : icosaShellCount 0 = 1 := rfl

/-- Layer-1: actual shell count is 5. -/
theorem icosa_shell_count_layer1 : icosaShellCount 1 = 5 := rfl

/-- Layer-2: actual shell count is 5. -/
theorem icosa_shell_count_layer2 : icosaShellCount 2 = 5 := rfl

/-- Layer-3: actual shell count is 1. -/
theorem icosa_shell_count_layer3 : icosaShellCount 3 = 1 := rfl

/-- Layer-1: ansatz value is 4. -/
theorem square_ansatz_layer1 : squareShellAnsatz 1 = 4 := by
  unfold squareShellAnsatz; decide

/-- Layer-2: ansatz value is 9. -/
theorem square_ansatz_layer2 : squareShellAnsatz 2 = 9 := by
  unfold squareShellAnsatz; decide

/-- Layer-3: ansatz value is 16. -/
theorem square_ansatz_layer3 : squareShellAnsatz 3 = 16 := by
  unfold squareShellAnsatz; decide

/-- Layer-1 mismatch: 5 ≠ 4. -/
theorem mismatch_layer1 :
    icosaShellCount 1 ≠ squareShellAnsatz 1 := by
  rw [icosa_shell_count_layer1, square_ansatz_layer1]
  decide

/-- Layer-2 mismatch: 5 ≠ 9. -/
theorem mismatch_layer2 :
    icosaShellCount 2 ≠ squareShellAnsatz 2 := by
  rw [icosa_shell_count_layer2, square_ansatz_layer2]
  decide

/-- Layer-3 mismatch: 1 ≠ 16. -/
theorem mismatch_layer3 :
    icosaShellCount 3 ≠ squareShellAnsatz 3 := by
  rw [icosa_shell_count_layer3, square_ansatz_layer3]
  decide

/--
M15:
The icosahedral shell-count profile is not equal to the (n+1)² ansatz
profile.  Hence the literal shell-count parametrization on Γ₀ does not
realize the downstream B₁ ansatz.
-/
theorem icosa_shell_count_ne_square_ansatz :
    icosaShellCount ≠ squareShellAnsatz := by
  intro h
  have : icosaShellCount 1 = squareShellAnsatz 1 := by rw [h]
  exact mismatch_layer1 this

/--
Existential form: there exists a layer where the two profiles differ.
-/
theorem exists_layer_with_mismatch :
    ∃ n : ℕ, icosaShellCount n ≠ squareShellAnsatz n :=
  ⟨1, mismatch_layer1⟩

/--
Stronger: for every off-diagonal layer 1 ≤ n ≤ 3, the icosahedral shell
count differs from the (n+1)² ansatz.
-/
theorem mismatch_at_every_offdiagonal_layer :
    icosaShellCount 1 ≠ squareShellAnsatz 1 ∧
    icosaShellCount 2 ≠ squareShellAnsatz 2 ∧
    icosaShellCount 3 ≠ squareShellAnsatz 3 :=
  ⟨mismatch_layer1, mismatch_layer2, mismatch_layer3⟩

end ShellCountSquareAnsatzFirewall
end A5Cosmology
