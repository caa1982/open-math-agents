import OMAStatements.S_oeis_a115041
import Mathlib

open OMA.S_oeis_a115041

theorem OMA.solution : type_of% @OMA.S_oeis_a115041.main := by
  intro p hp
  rcases hp.eq_two_or_odd' with rfl | ⟨k, rfl⟩
  · exact ⟨5, 3, 3, by norm_num, by norm_num⟩
  · exact ⟨k, k + 1, 2, le_rfl, by ring⟩
