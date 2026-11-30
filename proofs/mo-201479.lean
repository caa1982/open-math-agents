import OMAStatements.S_mo_201479
import Mathlib

open OMA.S_mo_201479

theorem OMA.solution : type_of% @OMA.S_mo_201479.main := by
  refine ⟨fun z h => ?_, fun w h => ?_⟩
  · linear_combination (4 * z ^ 4 - 4 * z ^ 3 + 8 * z - 4) * h
  · linear_combination 4 * h
