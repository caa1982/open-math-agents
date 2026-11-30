import OMAStatements.S_oeis_a285388
import Mathlib

open OMA.S_oeis_a285388

theorem OMA.S_oeis_a285388.partial_aux (m : ℕ) :
    Finset.sum (Finset.range m) (fun k => (Nat.cast (Nat.choose (2 * k) k) : ℚ) / (4 : ℚ) ^ k) =
      2 * m * (Nat.cast (Nat.choose (2 * m) m) : ℚ) / (4 : ℚ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Nat.succ_mul_centralBinom_succ m
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
    have h' : ((m : ℚ) + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℚ) =
        2 * (2 * m + 1) * (Nat.choose (2 * m) m : ℚ) := by exact_mod_cast h
    rw [pow_succ]
    field_simp
    push_cast
    linear_combination (-2 : ℚ) * h'

theorem OMA.solution : type_of% @OMA.S_oeis_a285388.main := by
  intro n hn
  unfold sumA
  rw [OMA.S_oeis_a285388.partial_aux]
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h4 : (4 : ℚ) ^ (n ^ 2) = 2 * 2 ^ (2 * n ^ 2 - 1) := by
    have e : 2 * n ^ 2 - 1 + 1 = 2 * n ^ 2 := by
      have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    calc (4 : ℚ) ^ (n ^ 2) = 2 ^ (2 * n ^ 2) := by rw [pow_mul]; norm_num
      _ = 2 ^ ((2 * n ^ 2 - 1) + 1) := by rw [e]
      _ = 2 * 2 ^ (2 * n ^ 2 - 1) := by rw [pow_succ]; ring
  rw [h4]
  push_cast
  field_simp
