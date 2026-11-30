import OMAStatements.S_mo_324546
import Mathlib

open OMA.S_mo_324546

theorem OMA.solution : type_of% @OMA.S_mo_324546.main := by
  intro n hn
  interval_cases n <;> decide
