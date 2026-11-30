import OMAStatements.S_mo_97949
import Mathlib

open OMA.S_mo_97949

theorem OMA.solution : type_of% @OMA.S_mo_97949.main := by
  intro A u v
  refine ⟨![u 1, v 0], ⟨⟨![u 0, u 1, v 0], rfl, rfl, rfl, rfl⟩, ⟨![u 1, v 0, v 1], rfl, rfl, rfl, rfl⟩⟩, ?_⟩
  rintro w ⟨⟨t, _, ht1, ht1', _⟩, ⟨s, hs0, hs1, hs1', _⟩⟩
  funext i
  fin_cases i
  · simp; rw [← ht1', ht1]
  · simp; rw [← hs1, hs1']
