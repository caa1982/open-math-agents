import OMAStatements.S_mo_124612
import Mathlib

open OMA.S_mo_124612

theorem OMA.solution : type_of% @OMA.S_mo_124612.main := by
  intro b t hb
  refine ⟨((hasDerivAt_id' t).const_mul (-b)).exp.congr_deriv (by ring), fun ht => ?_⟩
  rw [abs_of_pos (Real.exp_pos _), Real.log_exp]
  field_simp
