import OMAStatements.S_oeis_a338124
import Mathlib

open OMA.S_oeis_a338124

theorem OMA.solution : type_of% @OMA.S_oeis_a338124.main := by
  intro n hn
  have h : ¬ n ≤ 46 := by omega
  rw [a.eq_def]
  simp only [h, if_false]
