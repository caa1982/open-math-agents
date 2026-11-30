import OMAStatements.S_mo_453908
import Mathlib

open OMA.S_mo_453908

theorem OMA.solution : type_of% @OMA.S_mo_453908.main := by
  intro s h0 h1 h2 h3 h4
  constructor
  · field_simp
    ring
  · field_simp
    ring
