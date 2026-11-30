import OMAStatements.S_mo_418885
import Mathlib

open OMA.S_mo_418885

theorem OMA.solution : type_of% @OMA.S_mo_418885.main := by
  intro r d hd hr
  have hr0 : 0 < r := hd.trans hr
  have h1 : HasDerivAt (fun s : ℝ => s / d) (1 / d) r := (hasDerivAt_id' r).div_const d
  have h2 := (h1.log (by positivity)).div_const (2 * Real.pi)
  refine h2.congr_deriv ?_
  field_simp
