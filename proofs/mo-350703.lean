import OMAStatements.S_mo_350703
import Mathlib

open OMA.S_mo_350703

theorem OMA.solution : type_of% @OMA.S_mo_350703.main := by
  intro a b c d h
  have h1 : a = 0 ∨ c = 0 := by simpa using h 1 0
  have h2 : b = 0 ∨ d = 0 := by simpa using h 0 1
  have h3 : (a + b) * (c + d) = 1 := by simpa using h 1 1
  clear h
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all
