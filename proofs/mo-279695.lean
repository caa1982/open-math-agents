import OMAStatements.S_mo_279695
import Mathlib

open OMA.S_mo_279695

theorem OMA.solution : type_of% @OMA.S_mo_279695.main := by
  intro x y P Q h1 h2
  simp only
  rw [div_eq_iff h1]
  field_simp
  ring
