import OMAStatements.S_mo_395759
import Mathlib

open OMA.S_mo_395759

theorem OMA.solution : type_of% @OMA.S_mo_395759.main := by
  intro a b hab f hf
  have h1 : ContDiff ℝ 1 (deriv f) := by
    have hf' : ContDiff ℝ (1 + 1) f := by convert hf using 1; norm_num
    exact (contDiff_succ_iff_deriv.mp hf').2.2
  have hg : ContDiff ℝ 1 (fun y => Real.arctan (deriv f y)) := Real.contDiff_arctan.comp h1
  have hgd : Continuous (deriv (fun y => Real.arctan (deriv f y))) := hg.continuous_deriv le_rfl
  have hgdiff : Differentiable ℝ (fun y => Real.arctan (deriv f y)) := hg.differentiable one_ne_zero
  have hc : Continuous (deriv f) := h1.continuous
  have hs : Continuous (fun x => Real.sqrt (1 + (deriv f x) ^ 2)) := by fun_prop
  have hFTC : ∫ x in a..b, deriv (fun y => Real.arctan (deriv f y)) x =
      Real.arctan (deriv f b) - Real.arctan (deriv f a) :=
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hgdiff x)
      (hgd.intervalIntegrable a b)
  have hL : 0 < ∫ x in a..b, Real.sqrt (1 + (deriv f x) ^ 2) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hs.intervalIntegrable a b)
      (fun x _ => Real.sqrt_pos.mpr (by positivity)) hab
  rw [intervalIntegral.integral_sub (hgd.intervalIntegrable a b)
    ((hs.intervalIntegrable a b).const_mul _), intervalIntegral.integral_const_mul, hFTC]
  field_simp
  ring
