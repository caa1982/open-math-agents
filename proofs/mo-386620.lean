import OMAStatements.S_mo_386620
import Mathlib

open OMA.S_mo_386620

theorem OMA.solution : type_of% @OMA.S_mo_386620.main := by
  refine ⟨fun A B C => ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;>
      simp only [omega, Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_three] <;> ring
  · refine ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 1, 0, 0; 0, 0, 0],
      !![1 / 2, 0, 0; 0, -1 / 2, 0; 0, 0, 0], ?_, ?_, ?_, ?_⟩ <;>
      simp [omega, Matrix.trace, Fin.sum_univ_three] <;> norm_num
