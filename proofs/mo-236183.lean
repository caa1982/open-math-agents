import OMAStatements.S_mo_236183
import Mathlib

open OMA.S_mo_236183

theorem OMA.solution : type_of% @OMA.S_mo_236183.main := by
  intro m x; simpa using hasDerivAt_pow m x
