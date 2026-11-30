import OMAStatements.S_mo_453356
import Mathlib

open OMA.S_mo_453356

theorem OMA.solution : type_of% @OMA.S_mo_453356.main := by
  intro a b h
  rcases h with ha | hb
  · exact ⟨0, a⁻¹, by field_simp; ring⟩
  · exact ⟨-b⁻¹, 0, by field_simp; ring⟩
