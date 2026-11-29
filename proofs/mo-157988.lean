import OMAStatements.S_mo_157988
import Mathlib

open OMA.S_mo_157988

theorem S8_T (a b : ℝ) (n : ℕ) : ∀ m : ℕ,
    ∑ i ∈ Finset.range m, (a * (((i : ℝ) + 1/2) / n) + b) = a * ((m : ℝ) ^ 2 / 2) / n + m * b := by
  intro m
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_mo_157988.main := by
  intro n hn a b
  rw [S8_T a b n n]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
