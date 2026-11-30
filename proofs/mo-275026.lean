import OMAStatements.S_mo_275026
import Mathlib

open OMA.S_mo_275026

theorem OMA.solution : type_of% @OMA.S_mo_275026.main := by
  refine ⟨fun u _ _ => ?_, ?_⟩
  · simp only [integral_id]
    nlinarith [sq_nonneg (u - 1 / 3)]
  · simp only [integral_id]
    norm_num
