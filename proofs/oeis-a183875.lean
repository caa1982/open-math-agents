import OMAStatements.S_oeis_a183875
import Mathlib

open OMA.S_oeis_a183875

theorem cat_q (i : ℕ) : (catalan i : ℚ) = ((2 * i).factorial : ℚ) / ((i + 1) * (i.factorial * i.factorial)) := by
  have h := succ_mul_catalan_eq_centralBinom i
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have h2 : ((2 * i).choose i : ℚ) = (2 * i).factorial / (i.factorial * (2 * i - i).factorial) :=
    Nat.cast_choose ℚ (by omega)
  rw [show 2 * i - i = i by omega] at h2
  have h3 : ((i + 1 : ℕ) : ℚ) * (catalan i : ℚ) = ((2 * i).choose i : ℚ) := by exact_mod_cast h
  rw [h2] at h3
  have hi : ((i : ℚ) + 1) ≠ 0 := by positivity
  push_cast at h3
  rw [eq_div_iff (by positivity)] at h3
  field_simp
  linear_combination h3

theorem term (m i : ℕ) (hi : i ≤ m) :
    (1 : ℚ) / ((m + 1 : ℕ) : ℚ) * (((m + 1).choose (m + 1 - 1 - i) * (i + (m + 1) - 1).choose (m + 1 - 1) : ℕ) : ℚ) =
      (((m + i).choose (2 * i) : ℕ) : ℚ) * (catalan i : ℚ) := by
  rw [show m + 1 - 1 - i = m - i by omega, show i + (m + 1) - 1 = m + i by omega,
    show m + 1 - 1 = m by omega]
  push_cast
  rw [Nat.cast_choose ℚ (show m - i ≤ m + 1 by omega), Nat.cast_choose ℚ (show m ≤ m + i by omega),
    Nat.cast_choose ℚ (show 2 * i ≤ m + i by omega), cat_q,
    show m + 1 - (m - i) = i + 1 by omega, show m + i - m = i by omega,
    show m + i - 2 * i = m - i by omega]
  rw [Nat.factorial_succ m, Nat.factorial_succ i]
  push_cast
  have h1 : ((m - i).factorial : ℚ) ≠ 0 := by positivity
  have h2 : (i.factorial : ℚ) ≠ 0 := by positivity
  have h3 : (m.factorial : ℚ) ≠ 0 := by positivity
  have h4 : ((2 * i).factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem OMA.solution : type_of% @OMA.S_oeis_a183875.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold T A156017
  rw [show m + 1 - 1 = m by omega]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have := term m i (by omega)
  push_cast at this
  linear_combination (2 : ℚ) ^ m * this
