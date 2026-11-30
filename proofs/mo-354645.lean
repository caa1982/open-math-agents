import OMAStatements.S_mo_354645
import Mathlib

open OMA.S_mo_354645

theorem OMA.solution : type_of% @OMA.S_mo_354645.main := by
  intro a b c d f x _ _
  have h1 : ∀ z, (∫ y : ℝ, (c z * d y) * f y) = c z * ∫ y : ℝ, d y * f y := by
    intro z
    simp_rw [mul_assoc]
    exact MeasureTheory.integral_const_mul _ _
  have h2 : ∀ y, (∫ z : ℝ, (a x * b z) * (c z * d y)) = (a x * d y) * ∫ z : ℝ, b z * c z := by
    intro y
    have e : (fun z => (a x * b z) * (c z * d y)) = fun z => (a x * d y) * (b z * c z) := by
      ext z; ring
    rw [e]
    exact MeasureTheory.integral_const_mul _ _
  simp_rw [h1, h2]
  have e1 : (fun z => a x * b z * (c z * ∫ y : ℝ, d y * f y))
      = fun z => (a x * ∫ y : ℝ, d y * f y) * (b z * c z) := by
    ext z; ring
  have e2 : (fun y => a x * d y * (∫ z : ℝ, b z * c z) * f y)
      = fun y => (a x * ∫ z : ℝ, b z * c z) * (d y * f y) := by
    ext y; ring
  rw [e1, e2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  ring
