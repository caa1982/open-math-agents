import OMAStatements.S_mo_255268
import Mathlib

open OMA.S_mo_255268
open Real

theorem OMA.solution : type_of% @OMA.S_mo_255268.main := by
  have h4 : ∫ t in (0:ℝ)..(2 * π), (cos t) ^ 4 = 3 * π / 4 := by
    have := integral_cos_pow (a := 0) (b := 2 * π) (n := 2)
    norm_num at this
    rw [this]
    ring
  refine ⟨h4, fun C hC => ?_⟩
  rw [h4] at hC
  have hπ := Real.pi_pos
  by_contra hlt
  push_neg at hlt
  have : C ^ 4 * (3 * π / 4) < 8 / 3 * (3 * π / 4) :=
    mul_lt_mul_of_pos_right hlt (by positivity)
  linarith
