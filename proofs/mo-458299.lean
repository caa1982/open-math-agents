import OMAStatements.S_mo_458299
import Mathlib

open OMA.S_mo_458299

theorem OMA.solution : type_of% @OMA.S_mo_458299.main := by
  intro T
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  ring
