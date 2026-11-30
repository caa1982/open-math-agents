import OMAStatements.S_mo_162664
import Mathlib

open OMA.S_mo_162664

theorem OMA.solution : type_of% @OMA.S_mo_162664.main := by
  intro n Φ φ c hn hΦ hd hφ
  have hcont : Continuous Φ := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have heq : (fun t => (φ t / Φ t) * (∑ _i : Fin n, ∏ _j : Fin n, Φ t)) =
      fun t => (n : ℝ) * Φ t ^ (n - 1) * φ t := by
    funext t
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const,
      nsmul_eq_mul]
    have h1 : Φ t ^ n = Φ t * Φ t ^ (n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h1]
    field_simp [hΦ t]
  rw [heq]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    exact (hd t).pow n
  · apply Continuous.intervalIntegrable
    exact (continuous_const.mul (hcont.pow _)).mul hφ
