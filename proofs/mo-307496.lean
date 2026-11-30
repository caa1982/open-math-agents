import OMAStatements.S_mo_307496
import Mathlib

open OMA.S_mo_307496

theorem OMA.solution : type_of% @OMA.S_mo_307496.main := by
  intro x y
  refine ⟨by ring, fun h => ?_, fun h => ?_⟩
  · have h1 : x ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one]; exact h
    exact mul_nonneg (sq_nonneg x) (by linarith)
  · have h1 : 1 ≤ x ^ 2 := by rw [one_le_sq_iff_one_le_abs]; exact h
    nlinarith [sq_nonneg x]
