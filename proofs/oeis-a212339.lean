import OMAStatements.S_oeis_a212339
import Mathlib

open OMA.S_oeis_a212339
open PowerSeries

lemma sbD (f : ℕ → ℚ) :
    mk (shortBranches f) * (1 - X - X ^ 2 - 2 * X ^ 3) = mk f := by
  have hL : mk (shortBranches f) * (1 - X - X ^ 2 - 2 * X ^ 3) =
      mk (shortBranches f) - mk (shortBranches f) * X ^ 1 - mk (shortBranches f) * X ^ 2
      - C (2 : ℚ) * (mk (shortBranches f) * X ^ 3) := by
    simp only [map_ofNat]; ring
  rw [hL]
  ext n
  simp only [map_sub, coeff_mul_X_pow', coeff_C_mul, coeff_mk]
  rcases n with _ | _ | _ | n
  · simp [shortBranches]
  · simp [shortBranches]
  · simp [shortBranches]; ring
  · simp only [show 1 ≤ n + 1 + 1 + 1 by omega, show 2 ≤ n + 1 + 1 + 1 by omega,
      show 3 ≤ n + 1 + 1 + 1 by omega, if_true, show n + 1 + 1 + 1 - 1 = n + 2 by omega,
      show n + 1 + 1 + 1 - 2 = n + 1 by omega, show n + 1 + 1 + 1 - 3 = n by omega,
      show n + 1 + 1 + 1 = n + 3 by omega]
    have : shortBranches f (n + 3) = f (n + 3) + shortBranches f (n + 2) +
        shortBranches f (n + 1) + 2 * shortBranches f n := rfl
    rw [this]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a212339.main := by
  have hZ : zeroMarks * (1 - X - X ^ 2 - 2 * X ^ 3) = 1 := by
    unfold zeroMarks
    rw [sbD]
    ext n
    simp [coeff_one]
  have hA : mk a * (1 - X - X ^ 2 - 2 * X ^ 3) = markedRoot := by
    unfold a
    rw [sbD]
    ext n
    simp
  calc (1 - 2 * X) ^ 3 * (1 + X + X ^ 2) ^ 3 * mk a
      = (1 - X - X ^ 2 - 2 * X ^ 3) ^ 2 * (mk a * (1 - X - X ^ 2 - 2 * X ^ 3)) := by ring
    _ = (1 - X - X ^ 2 - 2 * X ^ 3) ^ 2 * markedRoot := by rw [hA]
    _ = X * (zeroMarks * (1 - X - X ^ 2 - 2 * X ^ 3) - shortLeft * (1 - X - X ^ 2 - 2 * X ^ 3)) *
        (zeroMarks * (1 - X - X ^ 2 - 2 * X ^ 3)) := by unfold markedRoot; ring
    _ = X * (1 - shortLeft * (1 - X - X ^ 2 - 2 * X ^ 3)) * 1 := by rw [hZ]
    _ = X ^ 4 * (5 + 4 * X + 4 * X ^ 2) := by unfold shortLeft; ring
