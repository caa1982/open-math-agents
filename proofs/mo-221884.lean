import OMAStatements.S_mo_221884
import Mathlib

open OMA.S_mo_221884

theorem OMA.solution : type_of% @OMA.S_mo_221884.main := by
  intro x y
  refine ⟨by ring, by ring, fun h => ?_⟩
  rcases h with h | h
  · have : 0 < x ^ 2 := by positivity
    nlinarith [sq_nonneg y]
  · have : 0 < y ^ 2 := by positivity
    nlinarith [sq_nonneg x]
