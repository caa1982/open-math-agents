import OMAStatements.S_mo_342501
import Mathlib

open OMA.S_mo_342501

theorem OMA.solution : type_of% @OMA.S_mo_342501.main := by
  intro E _ _ f hf
  obtain ⟨v, hv⟩ := hf 1
  refine ⟨(ContinuousLinearMap.id ℝ ℝ).smulRight v, fun t => ?_, ?_⟩
  · simp [hv]
  · exact ((ContinuousLinearMap.id ℝ ℝ).smulRight v).uniformContinuous
