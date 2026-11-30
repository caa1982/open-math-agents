import OMAStatements.S_mo_145852
import Mathlib

open OMA.S_mo_145852

theorem OMA.solution : type_of% @OMA.S_mo_145852.main := by
  intro n x hx
  refine ⟨fun i => ?_, forall_congr' fun i => ?_⟩
  · rw [sub_add_cancel, one_div, inv_inv]
  · rw [sub_nonneg, le_div_iff₀ (hx i), one_mul]
