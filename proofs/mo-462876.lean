import OMAStatements.S_mo_462876
import Mathlib

open OMA.S_mo_462876

theorem OMA.solution : type_of% @OMA.S_mo_462876.main := by
  refine ⟨fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [A]
  · rw [Matrix.charpoly_fin_two, show Polynomial.C (2 : ℚ) = 2 from map_ofNat _ 2]
    simp [A]
    ring
