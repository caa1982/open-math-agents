import OMAStatements.S_oeis_a357061
import Mathlib

open OMA.S_oeis_a357061

theorem OMA.solution : type_of% @OMA.S_oeis_a357061.main := by
  intro n hodd h5
  by_cases hn : n < 42
  · obtain ⟨k, rfl⟩ := hodd
    have hk : k < 21 := by omega
    have hk2 : 2 ≤ k := by omega
    interval_cases k <;> decide
  · have : a n = 0 := by
      unfold a
      rw [List.getD_eq_default]
      simp only [List.length_cons, List.length_nil]
      omega
    rw [this]; positivity
