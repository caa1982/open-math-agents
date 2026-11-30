import OMAStatements.S_mo_420964
import Mathlib

open OMA.S_mo_420964

theorem OMA.solution : type_of% @OMA.S_mo_420964.main := by
  intro c₁ c₂ J
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (ext i j; fin_cases i <;> fin_cases j <;>
    simp [c₁, c₂, J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply])
  intro h
  have := congrFun (congrFun h 0) 1
  simp [c₂] at this
