import OMAStatements.S_mo_404528
import Mathlib

open OMA.S_mo_404528

theorem OMA.solution : type_of% @OMA.S_mo_404528.main := by
  intro n a b hn ha hb
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h]; push_cast; ring
  · have hm : (a + b) % n = a + b - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hm, Nat.cast_sub (by omega)]
    push_cast
    field_simp <;> ring
