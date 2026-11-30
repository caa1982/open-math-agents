import OMAStatements.S_mo_428212
import Mathlib

open OMA.S_mo_428212

theorem OMA.solution : type_of% @OMA.S_mo_428212.main := by
  intro n hn
  refine ⟨fun a b => ⟨b - a, by ring, fun c h => by rw [← h]; ring⟩, fun c => ?_⟩
  exact (Equiv.addRight c).bijective
