import OMAStatements.S_mo_404475
import Mathlib

open OMA.S_mo_404475

theorem OMA.solution : type_of% @OMA.S_mo_404475.main := by
  intro d
  have e1 : Complex.exp (2 * Real.pi * Complex.I * ((1:ℂ) ^ 2 / (2 * 2))) = Complex.I := by
    rw [show 2 * (Real.pi:ℂ) * Complex.I * ((1:ℂ) ^ 2 / (2 * 2)) =
      ((Real.pi/2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  have e2 : Complex.exp (2 * Real.pi * Complex.I * ((2:ℂ) ^ 2 / (2 * 2))) = 1 := by
    rw [show 2 * (Real.pi:ℂ) * Complex.I * ((2:ℂ) ^ 2 / (2 * 2)) = 2 * Real.pi * Complex.I by ring]
    exact Complex.exp_two_pi_mul_I
  rw [show Finset.Icc (1:ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  rw [e1, e2]
  ring
