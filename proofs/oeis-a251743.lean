import OMAStatements.S_oeis_a251743
import Mathlib

open OMA.S_oeis_a251743
open PowerSeries

theorem cl (n : ℕ) : (a n : ℚ) * 3 = 3 * 2 ^ n + 2 * 4 ^ n - 5 := by
  induction n with
  | zero => simp [a]; norm_num
  | succ n ih =>
    have h : a (n + 1) = a n + (2 ^ (n + 1) + Nat.choose (2 ^ (n + 1)) 2) := by
      unfold a
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [h]
    push_cast
    rw [Nat.cast_choose_two]
    push_cast
    have e : ∀ k : ℕ, (4 : ℚ) ^ k = (2 ^ k) ^ 2 := fun k => by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e (n + 1)]
    rw [e n] at ih
    rw [pow_succ]
    linear_combination ih

theorem clz (n : ℕ) : (a n : ℤ) * 3 = 3 * 2 ^ n + 2 * 4 ^ n - 5 := by
  have := cl n
  exact_mod_cast this

theorem OMA.solution : type_of% @OMA.S_oeis_a251743.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n _
    have := cl n
    rw [pow_add, pow_mul]
    norm_num
    linear_combination this / 3
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have h0 := clz (m + 5)
    have h1 := clz (m + 4)
    have h2 := clz (m + 3)
    have h3 := clz (m + 2)
    have h4 := clz (m + 1)
    simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
    have : (a (m + 5) : ℤ) * 3 = (6 * a (m + 4) - 7 * a (m + 3) - 6 * a (m + 2) + 8 * a (m + 1)) * 3 := by
      rw [h0]
      linear_combination (-6) * h1 + 7 * h2 + 6 * h3 - 8 * h4
    linarith
  · have hq : ∀ F : PowerSeries ℚ, F * ((X - 1) * (2 * X - 1) * (4 * X - 1)) =
        C (8 : ℚ) * (F * X ^ 3) - C (14 : ℚ) * (F * X ^ 2) + C (7 : ℚ) * (F * X ^ 1) - F := by
      intro F; simp only [map_ofNat]; ring
    have hr : (X * (8 * X - 3) : PowerSeries ℚ) = C (8 : ℚ) * X ^ 2 - C (3 : ℚ) * X ^ 1 := by
      simp only [map_ofNat]; ring
    rw [hq, hr]
    ext n
    simp only [G, map_add, map_sub, coeff_mul_X_pow', coeff_C_mul, coeff_mk, coeff_C]
    by_cases hn : n < 4
    · interval_cases n <;> simp [a, Finset.sum_Icc_succ_top] <;> norm_num [Nat.choose_two_right]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      simp only [show m + 4 - 3 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega,
        show m + 4 - 1 = m + 3 by omega, show 3 ≤ m + 4 by omega, show 2 ≤ m + 4 by omega,
        show 1 ≤ m + 4 by omega, if_true,
        show m + 4 ≠ 0 by omega, show m + 1 ≠ 0 by omega, show m + 2 ≠ 0 by omega,
        show m + 3 ≠ 0 by omega, if_false]
      have h0 := cl (m + 4)
      have h1 := cl (m + 3)
      have h2 := cl (m + 2)
      have h3 := cl (m + 1)
      simp only [pow_succ] at h0 h1 h2 h3
      linear_combination (8 * h3 - 14 * h2 + 7 * h1 - h0) / 3
