import OMAStatements.S_mo_215296
import Mathlib

open OMA.S_mo_215296

theorem OMA.solution : type_of% @OMA.S_mo_215296.main := by
  intro r hr0 hr1
  have hq : ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < x^2 + y^2 := by
    intro x y h
    rcases h with h | h
    · have := lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 h)); nlinarith [sq_nonneg y]
    · have := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 h)); nlinarith [sq_nonneg x]
  have h1r : 0 < 1 - r := by linarith
  refine ⟨fun x y h => ?_, fun x y h => ?_, fun h => ?_, ?_⟩
  · have := hq x y h
    nlinarith [sq_nonneg (x + y), mul_pos h1r this, mul_nonneg hr0.le (sq_nonneg (x + y))]
  · have := hq x y h
    nlinarith [sq_nonneg (x - y), mul_pos h1r this, mul_nonneg hr0.le (sq_nonneg (x - y))]
  · have := congrFun (congrFun h 0) 1
    simp [R] at this
    linarith
  · unfold D
    rw [show (1:ℝ) + -r = 1 - r by ring, show (1:ℝ) - -r = 1 + r by ring, add_comm]
