import OMAStatements.S_mo_222250
import Mathlib

open OMA.S_mo_222250

theorem OMA.solution : type_of% @OMA.S_mo_222250.main := by
  refine ⟨fun n h1 h2 => ?_, by norm_num, by norm_num⟩
  interval_cases n <;> norm_num
