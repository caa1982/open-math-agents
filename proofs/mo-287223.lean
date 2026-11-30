import OMAStatements.S_mo_287223
import Mathlib

open OMA.S_mo_287223

theorem OMA.solution : type_of% @OMA.S_mo_287223.main := by
  intro D r tau u0
  refine ⟨fun n => (step D r tau)^[n] u0, rfl, fun n => ?_⟩
  exact Function.iterate_succ_apply' _ _ _
