import OMAStatements.S_mo_426463
import Mathlib

open OMA.S_mo_426463

theorem rt1_three {R : Type} [NonUnitalRing R] (h : ∀ x y : R, x * y = -(y * x))
    (x y z : R) : x * y * z + x * y * z = 0 := by
  have e : x * y * z = -(x * y * z) := by
    calc x * y * z = -(z * (x * y)) := h (x * y) z
      _ = -(z * x * y) := by rw [mul_assoc]
      _ = -(-(x * z) * y) := by rw [h z x]
      _ = x * (z * y) := by rw [neg_mul, neg_neg, mul_assoc]
      _ = x * (-(y * z)) := by rw [h z y]
      _ = -(x * y * z) := by rw [mul_neg, mul_assoc]
  rw [← sub_eq_zero, sub_eq_add_neg] at e
  simpa [neg_neg] using e

theorem rt1_fold {R : Type} [NonUnitalRing R] (l : List R) : l.foldl (· * ·) (0 : R) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [List.foldl] using ih

theorem OMA.solution : type_of% @OMA.S_mo_426463.main := by
  refine ⟨fun R _ h => ⟨rt1_three h, fun h2 x y z l => ?_⟩, fun R _ h => ?_⟩
  · have : x * y * z = 0 := h2 _ (rt1_three h x y z)
    rw [this]
    exact rt1_fold l
  · have h2 : (2:R) = 0 := by
      have := h 1 1
      rw [mul_one, eq_neg_iff_add_eq_zero] at this
      rw [← one_add_one_eq_two]
      exact this
    refine ⟨h2, fun x y => ?_⟩
    have hneg : ∀ a : R, -a = a := fun a => by
      rw [neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
    rw [h x y, hneg]
