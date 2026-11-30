import OMAStatements.S_mo_248806
import Mathlib

open OMA.S_mo_248806

theorem OMA.solution : type_of% @OMA.S_mo_248806.main := by
  intro wins
  refine ⟨?_, ?_, ?_⟩
  · intro k hk h
    rcases h with ⟨h1, h2⟩
    rcases Nat.lt_or_ge 1 k with hk2 | hk2
    · apply h2 1 hk2
      simp [List.count_cons]
      omega
    · have : k = 1 := by omega
      subst this
      simp at h1
  · intro h
    exact absurd h.1 (by decide)
  · refine ⟨by decide, ?_⟩
    intro b hb
    interval_cases b <;> decide
