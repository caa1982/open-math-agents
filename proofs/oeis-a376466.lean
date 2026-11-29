import OMAStatements.S_oeis_a376466
import Mathlib

open OMA.S_oeis_a376466

theorem key : ¬ a 9 ≡ a 1 [ZMOD 125] := by decide +kernel

/-- The second supercongruence fails at p = 5, n = 2, r = 1: a(9) - a(1) is 103 mod 125. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376466.main) := by
  intro h
  have h2 := h.2 5 (by norm_num) le_rfl 2 1 (by norm_num) le_rfl
  norm_num at h2
  exact key h2
