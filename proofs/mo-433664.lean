import OMAStatements.S_mo_433664
import Mathlib

open OMA.S_mo_433664

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_433664.main := by
  have hc : Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcont : Continuous (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) := by fun_prop
      have h0 := hcont.tendsto 0
      simp only [zero_mul, Real.sqrt_zero, mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
      simp only [Set.mem_Ioi]
      have h1 := ht.1
      have h2 := ht.2
      apply mul_pos Real.pi_pos
      apply Real.sqrt_pos.2
      nlinarith
  have := tendsto_inv_nhdsGT_zero.comp hc
  simpa [one_div, Function.comp_def] using this
