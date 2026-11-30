import OMAStatements.S_mo_284505
import Mathlib

open OMA.S_mo_284505

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_284505.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Measure.dirac_apply']
  · simp [Measure.dirac_apply']
  · rw [integral_dirac]
    simp
  · rw [integral_dirac]
    simp
