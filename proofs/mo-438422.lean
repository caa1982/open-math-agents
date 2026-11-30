import OMAStatements.S_mo_438422
import Mathlib

open OMA.S_mo_438422

theorem OMA.solution : type_of% @OMA.S_mo_438422.main := by
  intro x y t hx hy ht
  have hc : 0 < (Real.sqrt (4 * Real.pi * t))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have he : Real.exp (-((x + y) ^ 2) / (4 * t)) ≤ Real.exp (-((x - y) ^ 2) / (4 * t)) := by
    apply Real.exp_le_exp.2
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_pos hx hy]
  have hp : 0 < G t (x + y) := mul_pos hc (Real.exp_pos _)
  unfold G at *
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left he hc.le]
  · linarith
