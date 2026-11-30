import OMAStatements.S_mo_350690
import Mathlib

open OMA.S_mo_350690

theorem OMA.solution : type_of% @OMA.S_mo_350690.main := by
  intro n hn x h
  have e := h.unique (hasDerivAt_pow n x)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hx : x ^ (n - 1) = 0 := by
    rcases mul_eq_zero.mp e.symm with h1 | h1
    · exact absurd h1 hn0
    · exact h1
  have : x = 0 := (pow_eq_zero_iff (by omega)).mp hx
  rw [this, zero_pow (by omega)]
