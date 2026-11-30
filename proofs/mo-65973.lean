import OMAStatements.S_mo_65973
import Mathlib

open OMA.S_mo_65973

namespace OMA.S_mo_65973

theorem hv_s : Real.sqrt 199 < 142 / 10 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

theorem hv_k0 : ¬ (wilsonCCLower 2 0 (7 / 10) ≤ 1 / 2 ∧ 1 / 2 ≤ wilsonCCUpper 2 0 (7 / 10)) := by
  rintro ⟨-, h⟩
  have hs := hv_s
  have hs0 := Real.sqrt_nonneg (199 : ℝ)
  norm_num [wilsonCCUpper] at h
  linarith

theorem hv_k1 : wilsonCCLower 2 1 (7 / 10) ≤ 1 / 2 ∧ 1 / 2 ≤ wilsonCCUpper 2 1 (7 / 10) := by
  have hs0 := Real.sqrt_nonneg (199 : ℝ)
  constructor
  · norm_num [wilsonCCLower]
    linarith
  · norm_num [wilsonCCUpper]
    linarith

theorem hv_k2 : ¬ (wilsonCCLower 2 2 (7 / 10) ≤ 1 / 2 ∧ 1 / 2 ≤ wilsonCCUpper 2 2 (7 / 10)) := by
  rintro ⟨h, -⟩
  have hs := hv_s
  norm_num [wilsonCCLower] at h
  linarith

theorem hv_cov : wilsonCCCoverage 2 (7 / 10) (1 / 2) = 1 / 2 := by
  unfold wilsonCCCoverage
  rw [Finset.sum_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [if_neg hv_k0, if_pos hv_k1, if_neg hv_k2]
  norm_num

theorem hv_nom : 1 / 2 < nominalConfidence (7 / 10) := by
  unfold nominalConfidence
  set c := Real.sqrt (2 * Real.pi) with hc
  have hcpos : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hclt : c < 3857 / 1500 := by
    rw [hc, Real.sqrt_lt' (by norm_num)]
    have := Real.pi_lt_d2
    nlinarith
  have hmono : ∫ t in (-(7 / 10 : ℝ))..(7 / 10), c⁻¹ * (1 - t ^ 2 / 2) ≤
      ∫ t in (-(7 / 10 : ℝ))..(7 / 10), c⁻¹ * Real.exp (-(t ^ 2) / 2) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (by fun_prop : Continuous fun t : ℝ => c⁻¹ * (1 - t ^ 2 / 2)).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun t : ℝ => c⁻¹ * Real.exp (-(t ^ 2) / 2)).intervalIntegrable _ _
    · intro t _
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hcpos.le)
      have := Real.add_one_le_exp (-(t ^ 2) / 2)
      linarith
  have hI : ∫ t in (-(7 / 10 : ℝ))..(7 / 10), c⁻¹ * (1 - t ^ 2 / 2) = c⁻¹ * (3857 / 3000) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub, intervalIntegral.integral_div,
      integral_pow]
    · norm_num
    · exact intervalIntegrable_const
    · exact (by fun_prop : Continuous fun t : ℝ => t ^ 2 / 2).intervalIntegrable _ _
  rw [hI] at hmono
  have : 1 / 2 < c⁻¹ * (3857 / 3000) := by
    rw [← div_eq_inv_mul, lt_div_iff₀ hcpos]
    linarith
  linarith

end OMA.S_mo_65973

/-- Disproof: the Wilson score interval with continuity correction is not strictly conservative.
For n = 2, z = 7/10 (nominal level about 0.516) and p = 1/2 only k = 1 gives an interval containing
p, so the coverage is 1/2, below the nominal level. The source itself records this answer (Newcombe
1998 reports coverage below nominal); a check at the usual z = 1.96 also finds violations, but
certifying the normal integral there needs a much finer bound, so the small level is used. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65973.main) := by
  intro h
  have := h 2 (by norm_num) (7 / 10) (by norm_num) (1 / 2) (by norm_num) (by norm_num)
  rw [OMA.S_mo_65973.hv_cov] at this
  have := OMA.S_mo_65973.hv_nom
  linarith
