import OMAStatements.S_mo_353150
import Mathlib

open OMA.S_mo_353150

theorem OMA.solution : type_of% @OMA.S_mo_353150.main := by
  intro x y z
  have r1 : tableaux [3] row = 1 := by decide +kernel
  have r2 : tableaux [1, 2] row = 1 := by decide +kernel
  have r3 : tableaux [1, 1, 1] row = 1 := by decide +kernel
  have h1 : tableaux [3] hook = 1 := by decide +kernel
  have h2 : tableaux [1, 2] hook = 2 := by decide +kernel
  have h3 : tableaux [1, 1, 1] hook = 2 := by decide +kernel
  have c1 : tableaux [3] column = 1 := by decide +kernel
  have c2 : tableaux [1, 2] column = 1 := by decide +kernel
  have c3 : tableaux [1, 1, 1] column = 1 := by decide +kernel
  simp only [expand, schur3, schur21, r1, r2, r3, h1, h2, h3, c1, c2, c3]
  push_cast
  refine ⟨by ring, by ring, by ring⟩
