import OMAStatements.S_mo_447673
import Mathlib

open OMA.S_mo_447673

theorem OMA.solution : type_of% @OMA.S_mo_447673.main := by
  intro a k x hk hax
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hk
    · rw [Real.sqrt_eq_zero'] at h
      linarith
  · rintro rfl
    simp
