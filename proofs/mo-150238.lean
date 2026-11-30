import OMAStatements.S_mo_150238
import Mathlib

open OMA.S_mo_150238

theorem OMA.solution : type_of% @OMA.S_mo_150238.main := by
  refine ⟨fun t => ⟨?_, ?_, ?_⟩, fun b => ⟨max 0 (1 - b), le_max_left _ _, ?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M, N, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M, N, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [N]
  · simp only [N, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    have := le_max_right 0 (1 - b)
    linarith
