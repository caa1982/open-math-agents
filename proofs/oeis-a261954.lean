import OMAStatements.S_oeis_a261954
import Mathlib

open OMA.S_oeis_a261954

theorem L (j : ℕ) : (a (j + 6) : ℤ) - a (j + 2) = if j % 2 = 0 then 18 else 12 := by
  have e6 : a (j + 6) = if (j + 6) % 2 = 0 then 9 * ((j + 6) / 2 - 1) + 3
      else if (j + 6) % 4 = 1 then a (j + 4) + 9 else a (j + 4) + 3 := rfl
  have e4 : a (j + 4) = if (j + 4) % 2 = 0 then 9 * ((j + 4) / 2 - 1) + 3
      else if (j + 4) % 4 = 1 then a (j + 2) + 9 else a (j + 2) + 3 := rfl
  have e2 : a (j + 2) = if (j + 2) % 2 = 0 then 9 * ((j + 2) / 2 - 1) + 3
      else if (j + 2) % 4 = 1 then a j + 9 else a j + 3 := rfl
  split_ifs at e6 e4 e2 ⊢ <;> omega

theorem arec (k : ℕ) : (a (k + 7) : ℤ) = a (k + 5) + a (k + 3) - a (k + 1) := by
  rcases k with _ | k
  · decide
  · have h1 := L (k + 2)
    have h2 := L k
    rw [show k + 2 + 6 = k + 1 + 7 by ring, show k + 2 + 2 = k + 1 + 3 by ring] at h1
    rw [show k + 6 = k + 1 + 5 by ring, show k + 2 = k + 1 + 1 by ring] at h2
    have : (k + 2) % 2 = k % 2 := by omega
    rw [this] at h1
    linarith

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a261954.main := by
  refine ⟨?_, fun n hn => ?_⟩
  · have hq : ∀ F : PowerSeries ℚ, F * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1)) =
        F - F * X ^ 2 - F * X ^ 4 + F * X ^ 6 := by
      intro F; ring
    have hr : (7 * X ^ 6 + 6 * X ^ 5 + 8 * X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 + 3 * X + 1 : PowerSeries ℚ) =
        C (7 : ℚ) * X ^ 6 + C (6 : ℚ) * X ^ 5 + C (8 : ℚ) * X ^ 4 + C (3 : ℚ) * X ^ 3 +
        C (2 : ℚ) * X ^ 2 + C (3 : ℚ) * X ^ 1 + C (1 : ℚ) * X ^ 0 := by
      simp only [map_ofNat, map_one]; ring
    rw [hq, hr]
    ext n
    simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk]
    by_cases hn : n < 7
    · have v : a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 3 ∧ a 3 = 6 ∧ a 4 = 12 ∧ a 5 = 15 ∧ a 6 = 21 := by
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨v0, v1, v2, v3, v4, v5, v6⟩ := v
      interval_cases n <;> simp only [coeff_C, v0, v1, v2, v3, v4, v5, v6] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      have r := arec m
      have r' : (a (m + 7) : ℚ) = a (m + 5) + a (m + 3) - a (m + 1) := by exact_mod_cast r
      simp only [show m + 7 - 2 = m + 5 by omega, show m + 7 - 4 = m + 3 by omega,
        show m + 7 - 6 = m + 1 by omega, show 2 ≤ m + 7 by omega, show 4 ≤ m + 7 by omega,
        show 6 ≤ m + 7 by omega, if_true, r', coeff_C]
      norm_num
      split_ifs <;> first | omega | ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    rw [show m + 7 - 2 = m + 5 by omega, show m + 7 - 4 = m + 3 by omega,
      show m + 7 - 6 = m + 1 by omega]
    exact arec m
