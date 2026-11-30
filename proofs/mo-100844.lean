import OMAStatements.S_mo_100844
import Mathlib

open OMA.S_mo_100844

theorem OMA.solution : type_of% @OMA.S_mo_100844.main := by
  intro a b c d e f t
  refine ⟨Matrix.det_transvection_of_ne _ _ (by decide) _, ?_⟩
  simp [pf, skew, Matrix.transvection, Matrix.mul_apply, Fin.sum_univ_four, Matrix.add_apply,
    Matrix.single_apply, Matrix.one_apply, Matrix.transpose_apply]
  ring
