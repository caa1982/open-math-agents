import OMAStatements.S_mo_263974
import Mathlib

open OMA.S_mo_263974

theorem OMA.solution : type_of% @OMA.S_mo_263974.main := by
  intro R _ x y u
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [u, Matrix.mul_fin_two, add_comm]
  · simp [u, Matrix.det_fin_two_of]
  · constructor
    · intro h
      have := congrFun (congrFun h 0) 1
      simpa [u] using this
    · rintro rfl
      rfl
