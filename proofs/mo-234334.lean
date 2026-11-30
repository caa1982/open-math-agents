import OMAStatements.S_mo_234334
import Mathlib

open OMA.S_mo_234334

theorem OMA.solution : type_of% @OMA.S_mo_234334.main := by
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have p2 := Real.sqrt_nonneg 2
  have p3 := Real.sqrt_nonneg 3
  have h6 : (Real.sqrt 2 * Real.sqrt 3) ^ 2 = 6 := by rw [mul_pow, h2, h3]; norm_num
  nlinarith [mul_nonneg p2 p3]
