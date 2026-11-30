import OMAStatements.S_mo_435062
import Mathlib

open OMA.S_mo_435062

theorem OMA.solution : type_of% @OMA.S_mo_435062.main := by
  intro d hd
  rw [Finset.card_eq_one]
  refine ⟨1, ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, pow_one, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases h2.lt_or_eq with h | rfl
    · rwa [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt hd] at h3
    · simp [Nat.mod_self, Nat.mod_eq_of_lt hd] at h3
  · rintro rfl
    exact ⟨⟨le_refl _, hd.le⟩, rfl⟩
