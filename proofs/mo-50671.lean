import OMAStatements.S_mo_50671
import Mathlib

open OMA.S_mo_50671

theorem OMA.solution : type_of% @OMA.S_mo_50671.main := by
  refine ⟨by norm_num, by norm_num, hasDerivAt_const _ _, fun n => ?_, by norm_num⟩
  simp [integral_id]
