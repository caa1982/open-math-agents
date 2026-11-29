import OMAStatements.S_oeis_a261956
import Mathlib

open OMA.S_oeis_a261956
open PowerSeries

lemma step2 (k : ℕ) : a (k + 6) = a (k + 4) + inc (k + 6) := rfl

lemma inc8 (m : ℕ) : inc (m + 8) = inc m := by
  unfold inc
  have h1 : (m + 8) % 2 = m % 2 := by omega
  have h2 : (m + 8) % 8 = m % 8 := by omega
  rw [h1, h2]

lemma rec10 (m : ℕ) : a (m + 14) = a (m + 12) + a (m + 6) - a (m + 4) := by
  have e1 := step2 (m + 8)
  have e2 := step2 m
  have e3 := inc8 (m + 6)
  simp only [Nat.add_assoc, Nat.reduceAdd] at e1 e3
  rw [e1, e2, e3]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a261956.main := by
  refine ⟨?_, ?_⟩
  · have hL : (PowerSeries.mk a *
        ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1)) : PowerSeries ℤ) =
        PowerSeries.mk a * X ^ 10 - PowerSeries.mk a * X ^ 8
        - PowerSeries.mk a * X ^ 2 + PowerSeries.mk a := by
      ring
    have hR : (-(9 * X ^ 13 + 9 * X ^ 12 - 12 * X ^ 11 - 13 * X ^ 10 - 12 * X ^ 9 - 5 * X ^ 8 -
        3 * X ^ 7 - 3 * X ^ 6 - 9 * X ^ 5 - 6 * X ^ 4 - 6 * X ^ 3 - 5 * X ^ 2 - 3 * X - 1) :
        PowerSeries ℤ) = C (-9 : ℤ) * X ^ 13 + C (-9 : ℤ) * X ^ 12 + C (12 : ℤ) * X ^ 11 + C (13 : ℤ) * X ^ 10 + C (12 : ℤ) * X ^ 9 + C (5 : ℤ) * X ^ 8 + C (3 : ℤ) * X ^ 7 + C (3 : ℤ) * X ^ 6 + C (9 : ℤ) * X ^ 5 + C (6 : ℤ) * X ^ 4 + C (6 : ℤ) * X ^ 3 + C (5 : ℤ) * X ^ 2 + C (3 : ℤ) * X ^ 1 + C (1 : ℤ) * X ^ 0 := by
      simp only [map_neg, map_ofNat, map_one]; ring
    rw [hL, hR]
    ext n
    simp only [map_sub, map_add]
    simp only [coeff_C_mul_X_pow]
    simp only [coeff_mul_X_pow', coeff_mk]
    rcases Nat.lt_or_ge n 14 with h | h
    · interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
      have := rec10 m
      simp only [show 10 ≤ m + 14 by omega, show 8 ≤ m + 14 by omega, show 2 ≤ m + 14 by omega,
        if_true, show m + 14 - 10 = m + 4 by omega, show m + 14 - 8 = m + 6 by omega,
        show m + 14 - 2 = m + 12 by omega]
      simp only [show (m + 14 = 0) = False by simp only [eq_iff_iff, iff_false]; omega, show (m + 14 = 1) = False by simp only [eq_iff_iff, iff_false]; omega, show (m + 14 = 2) = False by simp only [eq_iff_iff, iff_false]; omega, show (m + 14 = 3) = False by simp only [eq_iff_iff, iff_false]; omega, show (m + 14 = 4) = False by simp only [eq_iff_iff, iff_false]; omega, show (m + 14 = 5) = False by simp only [eq_iff_iff, iff_false]; omega, show (m + 14 = 6) = False by simp only [eq_iff_iff, iff_false]; omega, show (m + 14 = 7) = False by simp only [eq_iff_iff, iff_false]; omega, show (m + 14 = 8) = False by simp only [eq_iff_iff, iff_false]; omega, show (m + 14 = 9) = False by simp only [eq_iff_iff, iff_false]; omega, show (m + 14 = 10) = False by simp only [eq_iff_iff, iff_false]; omega, show (m + 14 = 11) = False by simp only [eq_iff_iff, iff_false]; omega, show (m + 14 = 12) = False by simp only [eq_iff_iff, iff_false]; omega, show (m + 14 = 13) = False by simp only [eq_iff_iff, iff_false]; omega, if_false]
      linarith
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    rw [show m + 14 - 2 = m + 12 by omega, show m + 14 - 8 = m + 6 by omega,
      show m + 14 - 10 = m + 4 by omega]
    exact rec10 m
