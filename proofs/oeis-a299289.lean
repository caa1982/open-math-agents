import OMAStatements.S_oeis_a299289
import Mathlib

open OMA.S_oeis_a299289
open PowerSeries

lemma il (r m : ℕ) : interiorLayers r m = 4 * (r : ℚ) * m - m * (m + 1) := by
  induction m with
  | zero => simp [interiorLayers]
  | succ m ih =>
    unfold interiorLayers at *
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

lemma so (k : ℕ) : shell (2 * k + 1) = 26 * (k : ℚ) ^ 2 + 26 * k + 8 := by
  show 4 * (((2 * k : ℕ) : ℚ) + 1) + 2 * interiorLayers (2 * k + 1) (2 * k) +
      2 * ((((2 * k + 1) / 2 : ℕ) : ℚ) + 1) * ((((2 * k + 2) / 2 : ℕ) : ℚ) + 1) = _
  rw [il, show (2 * k + 1) / 2 = k by omega, show (2 * k + 2) / 2 = k + 1 by omega]
  push_cast; ring

lemma se (k : ℕ) : shell (2 * k + 2) = 26 * ((k : ℚ) + 1) ^ 2 + 2 := by
  show 4 * (((2 * k + 1 : ℕ) : ℚ) + 1) + 2 * interiorLayers (2 * k + 1 + 1) (2 * k + 1) +
      2 * ((((2 * k + 1 + 1) / 2 : ℕ) : ℚ) + 1) * ((((2 * k + 1 + 2) / 2 : ℕ) : ℚ) + 1) = _
  rw [il, show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1 + 2) / 2 = k + 1 by omega]
  push_cast; ring

lemma cf (n : ℕ) (hn : 0 < n) : shell n = (13 * (n : ℚ) ^ 2 + 7 / 2 + (-1) ^ n / 2) / 2 := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 1 ∨ n = 2 * k + 2 := ⟨(n - 1) / 2, by omega⟩
  · rw [so, show (-1 : ℚ) ^ (2 * k + 1) = -1 by rw [pow_add, pow_mul]; norm_num]
    push_cast; ring
  · rw [se, show (-1 : ℚ) ^ (2 * k + 2) = 1 by rw [pow_add, pow_mul]; norm_num]
    push_cast; ring

lemma rec4 (m : ℕ) : shell (m + 5) = 2 * shell (m + 4) - 2 * shell (m + 2) + shell (m + 1) := by
  rw [cf _ (by omega), cf (m + 4) (by omega), cf (m + 2) (by omega), cf (m + 1) (by omega)]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a299289.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    have hL : (PowerSeries.mk shell * ((1 - X) ^ 3 * (1 + X)) : PowerSeries ℚ) =
        PowerSeries.mk shell - C (2 : ℚ) * (PowerSeries.mk shell * X ^ 1)
        + C (2 : ℚ) * (PowerSeries.mk shell * X ^ 3) - PowerSeries.mk shell * X ^ 4 := by
      simp only [map_ofNat]; ring
    have hR : (1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4 : PowerSeries ℚ) =
        C (1 : ℚ) * X ^ 0 + C (6 : ℚ) * X ^ 1 + C (12 : ℚ) * X ^ 2 + C (6 : ℚ) * X ^ 3
        + C (1 : ℚ) * X ^ 4 := by
      simp only [map_ofNat, map_one]; ring
    rw [hL, hR]
    ext n
    simp only [map_sub, map_add]
    simp only [coeff_C_mul_X_pow]
    simp only [coeff_mul_X_pow', coeff_C_mul, coeff_mk]
    have s0 : shell 0 = 1 := rfl
    have s1 : shell 1 = 8 := by rw [show 1 = 2 * 0 + 1 by rfl, so]; norm_num
    have s2 : shell 2 = 28 := by rw [show 2 = 2 * 0 + 2 by rfl, se]; norm_num
    have s3 : shell 3 = 60 := by rw [show 3 = 2 * 1 + 1 by rfl, so]; norm_num
    have s4 : shell 4 = 106 := by rw [show 4 = 2 * 1 + 2 by rfl, se]; norm_num
    rcases Nat.lt_or_ge n 5 with h | h
    · interval_cases n <;> norm_num [s0, s1, s2, s3, s4]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have := rec4 m
      simp only [show 4 ≤ m + 5 by omega, show 3 ≤ m + 5 by omega, show 1 ≤ m + 5 by omega,
        if_true, show m + 5 - 4 = m + 1 by omega, show m + 5 - 3 = m + 2 by omega,
        show m + 5 - 1 = m + 4 by omega]
      simp only [show (m + 5 = 0) = False by simp only [eq_iff_iff, iff_false]; omega,
        show (m + 5 = 1) = False by simp only [eq_iff_iff, iff_false]; omega,
        show (m + 5 = 2) = False by simp only [eq_iff_iff, iff_false]; omega,
        show (m + 5 = 3) = False by simp only [eq_iff_iff, iff_false]; omega,
        show (m + 5 = 4) = False by simp only [eq_iff_iff, iff_false]; omega, if_false]
      linarith
  · intro n hn he
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 2 := ⟨(n - 2) / 2, by rcases he with ⟨j, hj⟩; omega⟩
    rw [se]; push_cast; ring
  · intro n ho
    obtain ⟨k, rfl⟩ := ho
    rw [show 2 * k + 1 = 2 * k + 1 from rfl, so]; push_cast; ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 3 = m + 2 by omega,
      show m + 5 - 4 = m + 1 by omega]
    exact rec4 m
