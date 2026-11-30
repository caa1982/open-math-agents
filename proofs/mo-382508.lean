import OMAStatements.S_mo_382508
import Mathlib

open OMA.S_mo_382508

theorem OMA.solution : type_of% @OMA.S_mo_382508.main := by
  intro n x y hxy
  by_cases hx : x = 0
  · exact Or.inl (Or.inl ⟨hx, fun hy => hxy (hx.trans hy.symm)⟩)
  · by_cases hy : y = 0
    · exact Or.inl (Or.inr ⟨hy, hx⟩)
    · exact Or.inr ⟨0, Or.inr ⟨rfl, hx⟩, Or.inl ⟨rfl, hy⟩⟩
