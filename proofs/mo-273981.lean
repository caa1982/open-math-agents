import OMAStatements.S_mo_273981
import Mathlib

open OMA.S_mo_273981

theorem OMA.solution : type_of% @OMA.S_mo_273981.main := by
  intro t
  constructor
  · rw [Matrix.det_fin_two]
    simp [M]
    linear_combination (-t ^ 2) * Complex.I_sq
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination (-t ^ 2) * Complex.I_sq | ring1
