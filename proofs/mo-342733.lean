import OMAStatements.S_mo_342733
import Mathlib

open OMA.S_mo_342733

theorem OMA.solution : type_of% @OMA.S_mo_342733.main := by
  refine ⟨by decide, by decide, ?_, fun a b c d => ?_⟩
  · decide
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply, Matrix.vecMul, dotProduct]
