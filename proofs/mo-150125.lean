import OMAStatements.S_mo_150125
import Mathlib

open OMA.S_mo_150125

theorem OMA.solution : type_of% @OMA.S_mo_150125.main := by
  intro E _ _ O
  have h2 : ‖(2:ℝ)‖ = 2 := by norm_num
  refine ⟨by fun_prop, by fun_prop, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [norm_smul, h2]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  · rw [smul_smul]; norm_num
  · rw [smul_smul]; norm_num
  · exact map_smul O (2:ℝ) x
