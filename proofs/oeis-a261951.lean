import OMAStatements.S_oeis_a261951
import Mathlib

open OMA.S_oeis_a261951

theorem incP (m : ℕ) : inc (m + 11) = inc (m + 3) := by
  have h1 : (m + 11) % 2 = (m + 3) % 2 := by omega
  have h2 : (m + 11) % 8 = (m + 3) % 8 := by omega
  simp only [inc, h1, h2]

theorem aS (m : ℕ) : a (m + 3) = a (m + 1) + inc (m + 3) := rfl

theorem arec (m : ℕ) : (a (m + 11) : ℤ) = a (m + 9) + a (m + 3) - a (m + 1) := by
  have e1 := aS (m + 8)
  have e2 := aS m
  rw [show m + 8 + 3 = m + 11 by ring, show m + 8 + 1 = m + 9 by ring, incP] at e1
  rw [e1, e2]; push_cast; ring

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a261951.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    rw [show m + 11 - 2 = m + 9 by omega, show m + 11 - 8 = m + 3 by omega,
      show m + 11 - 10 = m + 1 by omega]
    exact arec m
  · have hq : ∀ F : PowerSeries ℤ, F * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1)) =
        F - F * X ^ 2 - F * X ^ 8 + F * X ^ 10 := by
      intro F; ring
    have hr : (7 * X ^ 10 + 3 * X ^ 9 + 14 * X ^ 8 + 3 * X ^ 7 + 15 * X ^ 6 + 12 * X ^ 5 + 15 * X ^ 4 +
        9 * X ^ 3 + 8 * X ^ 2 + 3 * X + 1 : PowerSeries ℤ) =
        C (7 : ℤ) * X ^ 10 + C (3 : ℤ) * X ^ 9 + C (14 : ℤ) * X ^ 8 + C (3 : ℤ) * X ^ 7 +
        C (15 : ℤ) * X ^ 6 + C (12 : ℤ) * X ^ 5 + C (15 : ℤ) * X ^ 4 + C (9 : ℤ) * X ^ 3 +
        C (8 : ℤ) * X ^ 2 + C (3 : ℤ) * X ^ 1 + C (1 : ℤ) * X ^ 0 := by
      simp only [map_ofNat, map_one]; ring
    rw [hq, hr]
    ext n
    simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk]
    by_cases hn : n < 11
    · have v : a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 9 ∧ a 3 = 12 ∧ a 4 = 24 ∧ a 5 = 24 ∧ a 6 = 39 ∧
          a 7 = 27 ∧ a 8 = 54 ∧ a 9 = 33 ∧ a 10 = 69 := by
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := v
      interval_cases n <;> simp only [coeff_C, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
      simp only [show m + 11 - 2 = m + 9 by omega, show m + 11 - 8 = m + 3 by omega,
        show m + 11 - 10 = m + 1 by omega, show 2 ≤ m + 11 by omega, show 8 ≤ m + 11 by omega,
        show 10 ≤ m + 11 by omega, if_true, arec m, coeff_C]
      norm_num
      split_ifs <;> omega
