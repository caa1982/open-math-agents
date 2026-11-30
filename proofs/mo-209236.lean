import OMAStatements.S_mo_209236
import Mathlib

open OMA.S_mo_209236

theorem OMA.solution : type_of% @OMA.S_mo_209236.main := by
  refine ⟨fun u v => ?_, ⟨2 * Real.pi / 3, 2 * Real.pi / 3, ?_⟩⟩
  · have hu : u = (u + v) / 2 + (u - v) / 2 := by ring
    have hv : v = (u + v) / 2 - (u - v) / 2 := by ring
    have huv : u + v = 2 * ((u + v) / 2) := by ring
    set x := (u + v) / 2
    set y := (u - v) / 2
    rw [huv, hu, hv, Real.cos_add, Real.cos_sub, Real.cos_two_mul]
    nlinarith [sq_nonneg (Real.cos x + Real.cos y / 2), Real.cos_sq_le_one y]
  · have h1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
      norm_num
    have h2 : Real.cos (2 * Real.pi / 3 + 2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 + 2 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_three]
      norm_num
    rw [h1, h2]
    norm_num
