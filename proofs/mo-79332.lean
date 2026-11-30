import OMAStatements.S_mo_79332
import Mathlib

open OMA.S_mo_79332

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_79332.main := by
  intro x hx
  apply tendsto_tsum_of_dominated_convergence hx
  · intro k
    have hc : Tendsto (fun h : ℝ => (Real.sinc ((k : ℝ) * h) : ℂ) * x k) (𝓝 (0 : ℝ))
        (𝓝 ((Real.sinc ((k : ℝ) * 0) : ℂ) * x k)) := by
      apply Continuous.tendsto
      fun_prop
    rw [mul_zero, Real.sinc_zero, Complex.ofReal_one, one_mul] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  · refine Eventually.of_forall (fun h k => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |Real.sinc ((k : ℝ) * h)| * ‖x k‖ ≤ 1 * ‖x k‖ := by
          gcongr; exact Real.abs_sinc_le_one _
      _ = ‖x k‖ := one_mul _
