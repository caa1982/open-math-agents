import OMAStatements.S_mo_336246
import Mathlib

open OMA.S_mo_336246

theorem OMA.solution : type_of% @OMA.S_mo_336246.main := by
  intro M _ p q r a b c h1 h2 h3
  have := dist_triangle p q r
  constructor <;> linarith
