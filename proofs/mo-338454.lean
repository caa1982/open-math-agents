import OMAStatements.S_mo_338454
import Mathlib

open OMA.S_mo_338454

theorem OMA.solution : type_of% @OMA.S_mo_338454.main := by
  intro s hs
  have h1 : (-s).re < 0 := by simp; linarith
  have h2 : (-s - 1).re < 0 := by simp; linarith
  have e : ∀ t : ℝ, Complex.exp (-s * t) * (1 - Complex.exp (-t)) =
      Complex.exp (-s * t) - Complex.exp ((-s - 1) * t) := by
    intro t
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [e]
  rw [MeasureTheory.integral_sub (integrableOn_exp_mul_complex_Ioi h1 0)
    (integrableOn_exp_mul_complex_Ioi h2 0), integral_exp_mul_complex_Ioi h1 0,
    integral_exp_mul_complex_Ioi h2 0]
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have : (s + 1).re = 0 := by rw [h]; simp
    simp at this; linarith
  have hs1' : -s - 1 ≠ 0 := by
    intro h; apply hs1; linear_combination -h
  have hs0' : -s ≠ 0 := neg_ne_zero.mpr hs0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring
