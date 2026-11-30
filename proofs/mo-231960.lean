import OMAStatements.S_mo_231960
import Mathlib

open OMA.S_mo_231960

theorem OMA.solution : type_of% @OMA.S_mo_231960.main := by
  intro T a b c hT hb hc
  simp only [min_def]
  split_ifs <;> linarith
