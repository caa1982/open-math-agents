import OMAStatements.S_mo_212946
import Mathlib

open OMA.S_mo_212946

theorem OMA.solution : type_of% @OMA.S_mo_212946.main := by
  refine ⟨?_, ?_⟩
  · rw [intervalIntegral.integral_const]
    simp
  · rw [Ne, Complex.ofReal_eq_one]
    linarith [Real.pi_gt_three]
