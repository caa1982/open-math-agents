import OMAStatements.S_mo_156318
import Mathlib

open OMA.S_mo_156318

theorem OMA.solution : type_of% @OMA.S_mo_156318.main := by
  intro a ha
  refine ⟨Real.sqrt a, -Real.sqrt a, by ring, fun u v => ?_⟩
  have h := Real.sq_sqrt ha
  linear_combination (u * v) * h
