import OMAStatements.S_mo_424553
import Mathlib

open OMA.S_mo_424553

theorem OMA.solution : type_of% @OMA.S_mo_424553.main := by
  intro p q
  refine ⟨?_, fun h0 h1 => ?_⟩
  · rw [show (1 - p) - (1 - q) = -(p - q) by ring, abs_neg]
    ring
  · rw [abs_le]
    constructor <;> linarith
