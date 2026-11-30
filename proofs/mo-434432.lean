import OMAStatements.S_mo_434432
import Mathlib

open OMA.S_mo_434432

theorem OMA.solution : type_of% @OMA.S_mo_434432.main := by
  refine ⟨fun t => ⟨?_, ?_, ?_⟩, fun t => ⟨rfl, rfl⟩, fun p => ⟨rfl, rfl⟩, fun p q => ⟨?_, ?_⟩⟩
  · simp only [distSq, circle₁]; nlinarith [Real.sin_sq_add_cos_sq t]
  · simp only [distSq, circle₂]; nlinarith [Real.sin_sq_add_cos_sq t]
  · simp only [distSq, circle₃]; nlinarith [Real.sin_sq_add_cos_sq t]
  · simp only [distSq, swap₂₃]; ring
  · simp only [distSq, swap₁₃]; ring
