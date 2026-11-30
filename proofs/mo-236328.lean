import OMAStatements.S_mo_236328
import Mathlib

open OMA.S_mo_236328

theorem OMA.solution : type_of% @OMA.S_mo_236328.main := by
  intro d x y
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro k _
  ring
