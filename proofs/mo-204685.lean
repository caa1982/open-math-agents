import OMAStatements.S_mo_204685
import Mathlib

open OMA.S_mo_204685

theorem OMA.solution : type_of% @OMA.S_mo_204685.main := by
  refine ⟨?_, ?_⟩
  · intro g h
    ext i j; fin_cases i <;> fin_cases j <;> simp [cocycle]
  · rintro ⟨f, hf⟩
    have h1 := congrFun (congrFun (congrFun (congrFun (hf ((1 : ℤ), (0 : ℤ)) ((0 : ℤ), (1 : ℤ))) 0) 0) 1) 1
    have h2 := congrFun (congrFun (congrFun (congrFun (hf ((0 : ℤ), (1 : ℤ)) ((1 : ℤ), (0 : ℤ))) 0) 0) 1) 1
    simp [cup, cocycle] at h1 h2
    linarith
