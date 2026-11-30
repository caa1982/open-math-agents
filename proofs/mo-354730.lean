import OMAStatements.S_mo_354730
import Mathlib

open OMA.S_mo_354730

theorem OMA.solution : type_of% @OMA.S_mo_354730.main := by
  refine ⟨by simp, fun s t => ?_, fun t => ?_, fun t ht => ⟨Real.exp_pos _, ?_⟩⟩
  · rw [neg_add, Real.exp_add]
  · have h : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * -1) t :=
      (hasDerivAt_neg t).exp
    rw [mul_neg_one] at h
    exact h
  · calc Real.exp (-t) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
