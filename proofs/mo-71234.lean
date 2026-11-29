import OMAStatements.S_mo_71234
import Mathlib

open OMA.S_mo_71234

theorem OMA.solution : type_of% @OMA.S_mo_71234.main := by
  intro a x
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]
  ring
