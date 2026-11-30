import OMAStatements.S_mo_412588
import Mathlib

open OMA.S_mo_412588

theorem OMA.solution : type_of% @OMA.S_mo_412588.main := by
  intro l u h
  exact ⟨fun H => H u h le_rfl, fun hu x _ hx => lt_of_le_of_lt hx hu⟩
