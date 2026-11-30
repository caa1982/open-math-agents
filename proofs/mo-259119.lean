import OMAStatements.S_mo_259119
import Mathlib

open OMA.S_mo_259119

theorem OMA.solution : type_of% @OMA.S_mo_259119.main := by
  intro z x y S
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply tsum_congr; intro n; apply tsum_congr; intro m
    rw [show (n:ℝ) * (x + 2 * Real.pi) = n * x + n * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
  · apply tsum_congr; intro n; apply tsum_congr; intro m
    rw [mul_neg, Real.cos_neg]
  · apply tsum_congr; intro n; apply tsum_congr; intro m
    rw [show (m:ℝ) * (y + 2 * Real.pi) = m * y + m * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
  · apply tsum_congr; intro n; apply tsum_congr; intro m
    rw [mul_neg, Real.cos_neg]
