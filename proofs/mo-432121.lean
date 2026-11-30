import OMAStatements.S_mo_432121
import Mathlib

open OMA.S_mo_432121

theorem OMA.solution : type_of% @OMA.S_mo_432121.main := by
  intro M hM hpos
  rcases Int.isUnit_iff.1 ((Matrix.isUnit_iff_isUnit_det M).1 hM) with h | h
  · exact h
  · omega
