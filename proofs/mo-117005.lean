import OMAStatements.S_mo_117005
import Mathlib

open OMA.S_mo_117005

theorem OMA.solution : type_of% @OMA.S_mo_117005.main := by
  intro N
  rcases Int.even_or_odd' N with ⟨k, hk | hk⟩
  · refine ⟨k + 1, k, 1, 2, 2, 2, -1, -1, le_rfl, le_rfl, le_rfl, Or.inr rfl, Or.inr rfl, ?_⟩
    rw [hk]; ring
  · refine ⟨k + 1, k, 0, 2, 2, 2, -1, 1, le_rfl, le_rfl, le_rfl, Or.inr rfl, Or.inl rfl, ?_⟩
    rw [hk]; ring
