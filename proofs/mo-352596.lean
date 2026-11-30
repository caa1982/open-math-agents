import OMAStatements.S_mo_352596
import Mathlib

open OMA.S_mo_352596

theorem OMA.solution : type_of% @OMA.S_mo_352596.main := by
  intro a b
  constructor
  · intro h
    have h1 := h (Real.pi / 2)
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi_div_two, Real.cos_pi_div_two,
      Real.sin_pi, Real.cos_pi] at h1
    have : a * b = 0 := by linarith
    exact mul_eq_zero.mp this
  · rintro (rfl | rfl) x
    · rw [Real.sin_two_mul, Real.cos_two_mul]
      ring
    · ring
