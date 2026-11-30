import OMAStatements.S_oeis_a222066
import Mathlib

open OMA.S_oeis_a222066

theorem OMA.solution : type_of% @OMA.S_oeis_a222066.main := by
  have h : Real.sqrt 128 = 8 * Real.sqrt 2 := by
    rw [show (128 : ℝ) = 8 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  refine ⟨h, ?_⟩
  rw [h]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := by positivity
  field_simp
  nlinarith
