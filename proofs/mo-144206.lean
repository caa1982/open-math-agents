import OMAStatements.S_mo_144206
import Mathlib

open OMA.S_mo_144206

theorem OMA.solution : type_of% @OMA.S_mo_144206.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg TrivSqZeroExt.snd h; simp [eps] at this
  · ext <;> simp [eps]
  · intro x; constructor
    · intro h; have h2 := congrArg TrivSqZeroExt.snd h; simp [eps] at h2
      refine ⟨TrivSqZeroExt.inl x.snd, ?_⟩; ext <;> simp [eps, h2]
    · rintro ⟨y, rfl⟩; ext <;> simp [eps]
  · intro x hx h; have h2 := congrArg TrivSqZeroExt.snd h; simp [eps, hx] at h2
