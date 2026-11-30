import OMAStatements.S_mo_390251
import Mathlib

open OMA.S_mo_390251

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390251.main) := by
  intro H
  have hred : ReduciblePoly ((X : ℚ[X]) ^ 2 - 1) := by
    refine ⟨X - C 1, X + C 1, Polynomial.not_isUnit_X_sub_C 1, Polynomial.not_isUnit_X_add_C 1, ?_⟩
    simp only [map_one]; ring
  have h := H _ hred
  have e : (X : ℚ[X]) ^ 2 - 1 + 1 = X * X := by ring
  rw [e] at h
  rcases h.isUnit_or_isUnit rfl with h1 | h1 <;> exact Polynomial.not_isUnit_X h1
