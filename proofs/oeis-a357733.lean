import OMAStatements.S_oeis_a357733
import Mathlib

open OMA.S_oeis_a357733

theorem E2 (k : ℕ) : pell (2 * (k + 1) + 1) =
    (7 * (pell (2 * k + 1)).1 + 12 * (pell (2 * k + 1)).2,
      4 * (pell (2 * k + 1)).1 + 7 * (pell (2 * k + 1)).2) := by
  rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring]
  show (2 * (2 * (pell (2 * k + 1)).1 + 3 * (pell (2 * k + 1)).2) +
      3 * ((pell (2 * k + 1)).1 + 2 * (pell (2 * k + 1)).2),
    (2 * (pell (2 * k + 1)).1 + 3 * (pell (2 * k + 1)).2) +
      2 * ((pell (2 * k + 1)).1 + 2 * (pell (2 * k + 1)).2)) = _
  ext <;> simp only <;> ring

theorem par (k : ℕ) : (pell (2 * k + 1)).1 % 2 = 0 ∧ (pell (2 * k + 1)).2 % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [E2]; simp only; omega

theorem s4 (n : ℕ) : 4 * side (n + 1) = (pell (2 * (n / 2) + 1)).1 *
    (3 * (pell (2 * (n / 2) + 1)).2 + if n % 2 = 0 then -1 else 1) := by
  show 4 * ((pell (2 * (n / 2) + 1)).1 *
    (3 * (pell (2 * (n / 2) + 1)).2 + if n % 2 = 0 then -1 else 1) / 4) = _
  apply Int.mul_ediv_cancel'
  obtain ⟨h1, h2⟩ := par (n / 2)
  obtain ⟨c, hc⟩ : ∃ c, (pell (2 * (n / 2) + 1)).1 = 2 * c := ⟨(pell (2 * (n / 2) + 1)).1 / 2, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, 3 * (pell (2 * (n / 2) + 1)).2 + (if n % 2 = 0 then (-1 : ℤ) else 1) = 2 * d := by
    split_ifs
    · exact ⟨(3 * (pell (2 * (n / 2) + 1)).2 - 1) / 2, by omega⟩
    · exact ⟨(3 * (pell (2 * (n / 2) + 1)).2 + 1) / 2, by omega⟩
  rw [hc, hd]
  exact ⟨c * d, by ring⟩

theorem rec (m : ℕ) : side (m + 9) = 208 * side (m + 7) - 2718 * side (m + 5) +
    208 * side (m + 3) - side (m + 1) := by
  have h0 := s4 (m + 8)
  have h1 := s4 (m + 6)
  have h2 := s4 (m + 4)
  have h3 := s4 (m + 2)
  have h4 := s4 m
  rw [show (m + 8) / 2 = m / 2 + 1 + 1 + 1 + 1 by omega, show (m + 8) % 2 = m % 2 by omega] at h0
  rw [show (m + 6) / 2 = m / 2 + 1 + 1 + 1 by omega, show (m + 6) % 2 = m % 2 by omega] at h1
  rw [show (m + 4) / 2 = m / 2 + 1 + 1 by omega, show (m + 4) % 2 = m % 2 by omega] at h2
  rw [show (m + 2) / 2 = m / 2 + 1 by omega, show (m + 2) % 2 = m % 2 by omega] at h3
  rw [E2, E2, E2, E2] at h0
  rw [E2, E2, E2] at h1
  rw [E2, E2] at h2
  rw [E2] at h3
  simp only at h0 h1 h2 h3
  generalize (pell (2 * (m / 2) + 1)).1 = a at h0 h1 h2 h3 h4
  generalize (pell (2 * (m / 2) + 1)).2 = b at h0 h1 h2 h3 h4
  generalize (if m % 2 = 0 then (-1 : ℤ) else 1) = s at h0 h1 h2 h3 h4
  have : 4 * side (m + 9) = 4 * (208 * side (m + 7) - 2718 * side (m + 5) +
      208 * side (m + 3) - side (m + 1)) := by
    rw [show m + 9 = m + 8 + 1 by ring, show m + 7 = m + 6 + 1 by ring,
      show m + 5 = m + 4 + 1 by ring, show m + 3 = m + 2 + 1 by ring]
    linear_combination h0 - 208 * h1 + 2718 * h2 - 208 * h3 + h4
  omega

theorem vals : side 0 = 0 ∧ side 1 = 1 ∧ side 2 = 2 ∧ side 3 = 286 ∧ side 4 = 299 ∧
    side 5 = 56653 ∧ side 6 = 56834 ∧ side 7 = 11006686 ∧ side 8 = 11009207 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a357733.main := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8⟩ := vals
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    rw [show m + 9 - 2 = m + 7 by omega, show m + 9 - 4 = m + 5 by omega,
      show m + 9 - 6 = m + 3 by omega, show m + 9 - 8 = m + 1 by omega]
    exact rec m
  · simp only
    have hq : ∀ F : PowerSeries ℤ, F * ((X ^ 2 + 4 * X + 1) * (X ^ 2 - 4 * X + 1) *
        (X ^ 2 - 14 * X + 1) * (X ^ 2 + 14 * X + 1)) =
        F - C (208 : ℤ) * (F * X ^ 2) + C (2718 : ℤ) * (F * X ^ 4) - C (208 : ℤ) * (F * X ^ 6) +
          F * X ^ 8 := by
      intro F; simp only [map_ofNat]; ring
    have hr : (X * (1 + X) * (X ^ 6 + X ^ 5 + 77 * X ^ 4 - 194 * X ^ 3 + 77 * X ^ 2 + X + 1) :
        PowerSeries ℤ) = C (1 : ℤ) * X ^ 1 + C (2 : ℤ) * X ^ 2 + C (78 : ℤ) * X ^ 3 -
          C (117 : ℤ) * X ^ 4 - C (117 : ℤ) * X ^ 5 + C (78 : ℤ) * X ^ 6 + C (2 : ℤ) * X ^ 7 +
          C (1 : ℤ) * X ^ 8 := by
      simp only [map_ofNat, map_one]; ring
    rw [hq, hr]
    ext n
    simp only [map_add, map_sub, coeff_mul_X_pow', coeff_C_mul, coeff_mk]
    by_cases hn : n < 9
    · interval_cases n <;> simp only [coeff_C, v0, v1, v2, v3, v4, v5, v6, v7, v8] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
      have r := rec m
      simp only [show m + 9 - 2 = m + 7 by omega, show m + 9 - 4 = m + 5 by omega,
        show m + 9 - 6 = m + 3 by omega, show m + 9 - 8 = m + 1 by omega, show 2 ≤ m + 9 by omega,
        show 4 ≤ m + 9 by omega, show 6 ≤ m + 9 by omega, show 8 ≤ m + 9 by omega, if_true, r,
        coeff_C]
      norm_num
      split_ifs <;> first | omega | ring
