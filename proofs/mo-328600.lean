import OMAStatements.S_mo_328600
import Mathlib

open OMA.S_mo_328600
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_328600.main := by
  intro x y z
  refine ⟨by simp [Matrix.det_fin_two]; ring, fun h => by simp [Matrix.det_fin_two, h], ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr ⟨(mul_eq_zero.1 h1).resolve_left hx, (mul_eq_zero.1 h2).resolve_left hx⟩
  · rintro (h | ⟨h1, h2⟩) <;> simp [*]
