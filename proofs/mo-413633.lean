import OMAStatements.S_mo_413633
import Mathlib

open OMA.S_mo_413633

theorem OMA.solution : type_of% @OMA.S_mo_413633.main := by
  intro a v ha hv
  constructor
  · intro h
    have h2 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ v * a)
    rw [h] at h2
    have h3 : v * v = v * a := by nlinarith
    have := mul_left_cancel₀ hv.ne' h3
    linarith
  · rintro rfl
    exact Real.sqrt_mul_self hv.le
