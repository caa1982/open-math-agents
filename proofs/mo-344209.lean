import OMAStatements.S_mo_344209
import Mathlib

open OMA.S_mo_344209

theorem OMA.solution : type_of% @OMA.S_mo_344209.main := by
  refine ⟨fun u y => ?_, fun u => ?_, fun u hu => ?_⟩
  · rw [show (u ^ 2 - 1) ^ 3 + (u ^ 2 - 1) ^ 2 = ((u ^ 2 - 1) * u) ^ 2 by ring]
    exact sq_eq_sq_iff_eq_or_eq_neg
  · rw [eq_neg_iff_add_eq_zero, ← two_mul, mul_eq_zero, mul_eq_zero]
    simp only [two_ne_zero, false_or]
    rw [sub_eq_zero, sq_eq_one_iff]
    tauto
  · rcases hu with rfl | rfl | rfl <;> norm_num
