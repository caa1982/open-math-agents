import OMAStatements.S_oeis_a371761
import Mathlib

open OMA.S_oeis_a371761

theorem a371761_log (n : ℕ) : Nat.log2 (2 ^ (n + 1) - 1) = n := by
  rw [Nat.log2_eq_log_two]
  have h1 : 2 ^ n ≤ 2 ^ (n + 1) - 1 := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega
  have h2 : 2 ^ (n + 1) - 1 < 2 ^ (n + 1) := by
    have := Nat.one_le_two_pow (n := n + 1); omega
  exact Nat.log_eq_of_pow_le_of_lt_pow h1 h2

theorem a371761_B (n c : ℕ) : B (2 ^ (n + 1)) c =
    if c ≤ n + 1 then 0 else
      ∑ j ∈ Finset.range (c - n - 1 + 1),
        ((c - n - 1 + 1).choose j - if j = c - n - 1 then 1 else 0) * B (2 ^ n) (n + j) := by
  rw [B]
  have hr : ¬ 2 ^ (n + 1) ≤ 1 := by
    have := Nat.one_lt_two_pow (n := n + 1) (by omega); omega
  have hs : 2 ^ (n + 1) - 2 ^ n = 2 ^ n := by rw [pow_succ]; omega
  simp only [hr, if_false, a371761_log, hs]

theorem OMA.solution : type_of% @OMA.S_oeis_a371761.main := by
  intro n
  induction n with
  | zero =>
    intro k
    rw [B]
    simp only [pow_zero, le_refl, if_true, zero_add, A, Finset.sum_range_succ', Nat.choose_zero_right]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
      rw [Finset.sum_eq_zero]
      · simp
      · intro j _
        simp
  | succ n ih =>
    intro k
    rw [a371761_B]
    rw [A]
    rcases k with _ | k
    · simp
    · have h1 : ¬ n + 1 + (k + 1) ≤ n + 1 := by omega
      have h2 : n + 1 + (k + 1) - n - 1 = k + 1 := by omega
      rw [if_neg h1, h2]
      apply Finset.sum_congr rfl
      intro j _
      rw [ih j]
