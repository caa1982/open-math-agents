import OMAStatements.S_mo_277827
import Mathlib

open OMA.S_mo_277827

theorem OMA.solution : type_of% @OMA.S_mo_277827.main := by
  intro t c ht
  have e : (fun x : ℝ => Real.exp (-t * (x ^ 2 + c)))
      = fun x => Real.exp (-t * c) * Real.exp (-t * x ^ 2) := by
    ext x; rw [← Real.exp_add]; ring_nf
  rw [e, MeasureTheory.integral_const_mul, integral_gaussian]
