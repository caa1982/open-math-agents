import OMAStatements.S_mo_426463
import Mathlib

open OMA.S_mo_426463

theorem OMA.solution : type_of% @OMA.S_mo_426463.main := by
  intro R _ h
  have h2 : (2:R) = 0 := by
    have := h 1 1
    rw [mul_one, eq_neg_iff_add_eq_zero] at this
    rw [← one_add_one_eq_two]
    exact this
  refine ⟨h2, fun x y => ?_⟩
  have hneg : ∀ a : R, -a = a := fun a => by
    rw [neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
  rw [h x y, hneg]
