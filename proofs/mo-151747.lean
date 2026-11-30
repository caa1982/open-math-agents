import OMAStatements.S_mo_151747
import Mathlib

open OMA.S_mo_151747

theorem OMA.solution : type_of% @OMA.S_mo_151747.main := by
  intro b x c h0 h1 h2 h3
  have hb : b = c + 3/2 := by simp only [c]; ring
  clear_value c
  subst hb
  simp only [trunc, rising, Finset.sum_range_succ, Finset.prod_range_succ, Finset.sum_range_zero,
    Finset.prod_range_zero, Nat.factorial]
  push_cast
  field_simp
  ring
