import OMAStatements.S_mo_212259
import Mathlib

open OMA.S_mo_212259

theorem OMA.solution : type_of% @OMA.S_mo_212259.main := by
  refine ⟨fun x y h => ?_, ?_⟩
  · rw [div_eq_iff (sub_ne_zero.2 h)]; ring
  · simp
