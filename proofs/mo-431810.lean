import OMAStatements.S_mo_431810
import Mathlib

open OMA.S_mo_431810

theorem OMA.solution : type_of% @OMA.S_mo_431810.main := by
  intro a b c z hz
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hd : a / z = a * z ^ 4 := by
    rw [div_eq_iff hz0]; linear_combination (-a) * hz
  refine ⟨![1, z, z ^ 2, z ^ 3, z ^ 4], by simp, ?_⟩
  rw [hd]
  funext j
  fin_cases j <;>
    simp [periodic, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  · ring
  · linear_combination (-a) * hz
  · linear_combination (-a * z) * hz
  · linear_combination (-a * z ^ 2) * hz
  · linear_combination (-(c + a * z ^ 3)) * hz
