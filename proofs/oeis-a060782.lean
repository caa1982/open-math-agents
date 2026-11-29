import OMAStatements.S_oeis_a060782
import Mathlib

open OMA.S_oeis_a060782

theorem OMA.solution : type_of% @OMA.S_oeis_a060782.main := by
  intro n _
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : n % 2 = 0 := Nat.even_iff.mp h
    simp [a, this]
  · have : n % 2 = 1 := Nat.odd_iff.mp h
    simp [a, this]
