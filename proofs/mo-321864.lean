import OMAStatements.S_mo_321864
import Mathlib

open OMA.S_mo_321864

theorem OMA.solution : type_of% @OMA.S_mo_321864.main := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [orderOf_eq_iff (by norm_num)]
  decide +kernel
