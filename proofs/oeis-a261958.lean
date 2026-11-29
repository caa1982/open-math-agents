import OMAStatements.S_oeis_a261958
import Mathlib

open OMA.S_oeis_a261958
open PowerSeries

lemma step2 (k : ℕ) : a (k + 3) = a (k + 1) + inc (k + 3) := rfl

lemma inc8 (m : ℕ) : inc (m + 8) = inc m := by
  unfold inc
  have h1 : (m + 8) % 2 = m % 2 := by omega
  have h2 : (m + 8) % 8 = m % 8 := by omega
  rw [h1, h2]

lemma rec10 (m : ℕ) : (a (m + 11) : ℤ) = a (m + 9) + a (m + 3) - a (m + 1) := by
  have e1 := step2 (m + 8)
  have e2 := step2 m
  have e3 := inc8 (m + 3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at e1 e3
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a261958.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    rw [show m + 11 - 2 = m + 9 by omega, show m + 11 - 8 = m + 3 by omega,
      show m + 11 - 10 = m + 1 by omega]
    exact rec10 m
  · have hL : (PowerSeries.mk (fun n => (a n : ℤ)) *
        ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1)) : PowerSeries ℤ) =
        PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 10
        - PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 8
        - PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 2
        + PowerSeries.mk (fun n => (a n : ℤ)) := by
      ring
    have hR : (X ^ 10 + 4 * X ^ 9 + 3 * X ^ 8 + 4 * X ^ 7 + 4 * X ^ 6 + 16 * X ^ 5 + 12 * X ^ 4 +
        12 * X ^ 3 + 11 * X ^ 2 + 4 * X + 1 : PowerSeries ℤ) =
        C (1 : ℤ) * X ^ 10 + C (4 : ℤ) * X ^ 9 + C (3 : ℤ) * X ^ 8 + C (4 : ℤ) * X ^ 7
        + C (4 : ℤ) * X ^ 6 + C (16 : ℤ) * X ^ 5 + C (12 : ℤ) * X ^ 4 + C (12 : ℤ) * X ^ 3
        + C (11 : ℤ) * X ^ 2 + C (4 : ℤ) * X ^ 1 + C (1 : ℤ) * X ^ 0 := by
      simp only [map_ofNat, map_one]; ring
    rw [hL, hR]
    ext n
    simp only [map_sub, map_add]
    simp only [coeff_C_mul_X_pow]
    simp only [coeff_mul_X_pow', coeff_mk]
    rcases Nat.lt_or_ge n 11 with h | h
    · interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
      have := rec10 m
      simp only [show 10 ≤ m + 11 by omega, show 8 ≤ m + 11 by omega, show 2 ≤ m + 11 by omega,
        if_true, show m + 11 - 10 = m + 1 by omega, show m + 11 - 8 = m + 3 by omega,
        show m + 11 - 2 = m + 9 by omega]
      simp only [show (m + 11 = 0) = False by simp only [eq_iff_iff, iff_false]; omega, show (m + 11 = 1) = False by simp only [eq_iff_iff, iff_false]; omega, show (m + 11 = 2) = False by simp only [eq_iff_iff, iff_false]; omega, show (m + 11 = 3) = False by simp only [eq_iff_iff, iff_false]; omega, show (m + 11 = 4) = False by simp only [eq_iff_iff, iff_false]; omega, show (m + 11 = 5) = False by simp only [eq_iff_iff, iff_false]; omega, show (m + 11 = 6) = False by simp only [eq_iff_iff, iff_false]; omega, show (m + 11 = 7) = False by simp only [eq_iff_iff, iff_false]; omega, show (m + 11 = 8) = False by simp only [eq_iff_iff, iff_false]; omega, show (m + 11 = 9) = False by simp only [eq_iff_iff, iff_false]; omega, show (m + 11 = 10) = False by simp only [eq_iff_iff, iff_false]; omega, if_false]
      linarith
