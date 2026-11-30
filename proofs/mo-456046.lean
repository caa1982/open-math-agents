import OMAStatements.S_mo_456046
import Mathlib

open OMA.S_mo_456046

theorem OMA.solution : type_of% @OMA.S_mo_456046.main := by
  intro n I J hIJ x hx
  have h1 : I (J x) = (-Complex.I) • J x := by rw [hIJ, hx, map_smul, neg_smul]
  refine ⟨h1, fun hJ => ?_⟩
  have h2 : I (J x) = -x := by
    rw [hJ, map_smul, hx, smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [h1, hJ, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h2
  have h3 : (2:ℂ) • x = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h2]
    simp
  rcases smul_eq_zero.1 h3 with h | h
  · norm_num at h
  · exact h
