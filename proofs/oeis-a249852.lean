import OMAStatements.S_oeis_a249852
import Mathlib

open OMA.S_oeis_a249852
open PowerSeries

lemma bq : ∀ q : ℕ, b (4 * q + 1) = 10 * q + 2 ∧ b (4 * q + 2) = 10 * q + 5 ∧
    b (4 * q + 3) = 10 * q + 7 ∧ b (4 * q + 4) = 10 * q + 9
  | 0 => by decide
  | q + 1 => by
    obtain ⟨-, -, -, h4⟩ := bq q
    have e1 : b (4 * q + 5) = b (4 * q + 4) + d (4 * q + 5) := rfl
    have e2 : b (4 * q + 6) = b (4 * q + 5) + d (4 * q + 6) := rfl
    have e3 : b (4 * q + 7) = b (4 * q + 6) + d (4 * q + 7) := rfl
    have e4 : b (4 * q + 8) = b (4 * q + 7) + d (4 * q + 8) := rfl
    have d1 : d (4 * q + 5) = 3 := by unfold d; split_ifs <;> omega
    have d2 : d (4 * q + 6) = 3 := by unfold d; split_ifs <;> omega
    have d3 : d (4 * q + 7) = 2 := by unfold d; split_ifs <;> omega
    have d4 : d (4 * q + 8) = 2 := by unfold d; split_ifs <;> omega
    rw [show 4 * (q + 1) + 1 = 4 * q + 5 by ring, show 4 * (q + 1) + 2 = 4 * q + 6 by ring,
      show 4 * (q + 1) + 3 = 4 * q + 7 by ring, show 4 * (q + 1) + 4 = 4 * q + 8 by ring]
    omega

lemma aq : ∀ q : ℕ, (a (4 * q + 1) : ℤ) = 20 * q ^ 2 + 13 * q + 2 ∧
    (a (4 * q + 2) : ℤ) = 20 * q ^ 2 + 23 * q + 7 ∧
    (a (4 * q + 3) : ℤ) = 20 * q ^ 2 + 33 * q + 14 ∧
    (a (4 * q + 4) : ℤ) = 20 * q ^ 2 + 43 * q + 23
  | 0 => by decide
  | q + 1 => by
    obtain ⟨-, -, -, h4⟩ := aq q
    obtain ⟨b1, b2, b3, b4⟩ := bq (q + 1)
    have e1 : a (4 * q + 5) = a (4 * q + 4) + b (4 * q + 5) := rfl
    have e2 : a (4 * q + 6) = a (4 * q + 5) + b (4 * q + 6) := rfl
    have e3 : a (4 * q + 7) = a (4 * q + 6) + b (4 * q + 7) := rfl
    have e4 : a (4 * q + 8) = a (4 * q + 7) + b (4 * q + 8) := rfl
    rw [show 4 * (q + 1) + 1 = 4 * q + 5 by ring, show 4 * (q + 1) + 2 = 4 * q + 6 by ring,
      show 4 * (q + 1) + 3 = 4 * q + 7 by ring, show 4 * (q + 1) + 4 = 4 * q + 8 by ring] at *
    rw [e4, e3, e2, e1]
    push_cast
    rw [h4, b1, b2, b3, b4]
    push_cast
    refine ⟨by ring, by ring, by ring, by ring⟩

def E (n : ℕ) : ℤ := if n % 4 < 2 then 1 else -1

lemma cf (n : ℕ) : 4 * (a n : ℤ) = 5 * n ^ 2 + 3 * n + 1 - E n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  obtain ⟨q, rfl | rfl | rfl | rfl⟩ : ∃ q, n = 4 * q + 1 ∨ n = 4 * q + 2 ∨ n = 4 * q + 3 ∨
      n = 4 * q + 4 := ⟨(n - 1) / 4, by omega⟩
  · rw [(aq q).1, show E (4 * q + 1) = 1 by unfold E; split_ifs <;> omega]; push_cast; ring
  · rw [(aq q).2.1, show E (4 * q + 2) = -1 by unfold E; split_ifs <;> omega]; push_cast; ring
  · rw [(aq q).2.2.1, show E (4 * q + 3) = -1 by unfold E; split_ifs <;> omega]; push_cast; ring
  · rw [(aq q).2.2.2, show E (4 * q + 4) = 1 by unfold E; split_ifs <;> omega]; push_cast; ring

lemma E2 (n : ℕ) : E (n + 2) = - E n := by
  unfold E; split_ifs <;> omega

lemma rec5 (m : ℕ) : (a (m + 5) : ℤ) =
    3 * a (m + 4) - 4 * a (m + 3) + 4 * a (m + 2) - 3 * a (m + 1) + a m := by
  have h0 := cf m
  have h1 := cf (m + 1)
  have h2 := cf (m + 2)
  have h3 := cf (m + 3)
  have h4 := cf (m + 4)
  have h5 := cf (m + 5)
  have g2 := E2 m
  have g3 := E2 (m + 1)
  have g4 := E2 (m + 2)
  have g5 := E2 (m + 3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at g3 g4 g5
  have : 4 * ((a (m + 5) : ℤ) -
      (3 * a (m + 4) - 4 * a (m + 3) + 4 * a (m + 2) - 3 * a (m + 1) + a m)) = 0 := by
    push_cast at *
    linear_combination h5 - 3 * h4 + 4 * h3 - 4 * h2 + 3 * h1 - h0 + g2 - 3 * g3 + 3 * g4 - g5
  omega

lemma Eq1 (n : ℕ) : ((E n : ℤ) : ℚ) = (-1) ^ (n / 2) := by
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h
  · rw [show n / 2 = 2 * (n / 4) + 0 by omega, pow_add, pow_mul]; simp [E, h]
  · rw [show n / 2 = 2 * (n / 4) + 0 by omega, pow_add, pow_mul]; simp [E, h]
  · rw [show n / 2 = 2 * (n / 4) + 1 by omega, pow_add, pow_mul]; simp [E, h]
  · rw [show n / 2 = 2 * (n / 4) + 1 by omega, pow_add, pow_mul]; simp [E, h]

theorem OMA.solution : type_of% @OMA.S_oeis_a249852.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega,
      show m + 5 - 5 = m by omega]
    exact rec5 m
  · have hL : (PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X ^ 2 + 1)) :
        PowerSeries ℤ) =
        PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 5
        - C (3 : ℤ) * (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 4)
        + C (4 : ℤ) * (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 3)
        - C (4 : ℤ) * (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 2)
        + C (3 : ℤ) * (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 1)
        - PowerSeries.mk (fun n => (a n : ℤ)) := by
      simp only [map_ofNat]; ring
    have hR : (-(X * (X ^ 3 + X ^ 2 + X + 2)) : PowerSeries ℤ) =
        C (-1 : ℤ) * X ^ 4 + C (-1 : ℤ) * X ^ 3 + C (-1 : ℤ) * X ^ 2 + C (-2 : ℤ) * X ^ 1 := by
      simp only [map_neg, map_ofNat, map_one]; ring
    rw [hL, hR]
    ext n
    simp only [map_sub, map_add]
    simp only [coeff_C_mul_X_pow]
    simp only [coeff_mul_X_pow', coeff_C_mul, coeff_mk]
    rcases Nat.lt_or_ge n 5 with h | h
    · interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have := rec5 m
      simp only [show 5 ≤ m + 5 by omega, show 4 ≤ m + 5 by omega, show 3 ≤ m + 5 by omega,
        show 2 ≤ m + 5 by omega, show 1 ≤ m + 5 by omega,
        if_true, show m + 5 - 5 = m by omega, show m + 5 - 4 = m + 1 by omega,
        show m + 5 - 3 = m + 2 by omega, show m + 5 - 2 = m + 3 by omega,
        show m + 5 - 1 = m + 4 by omega]
      simp only [show (m + 5 = 4) = False by simp only [eq_iff_iff, iff_false]; omega,
        show (m + 5 = 3) = False by simp only [eq_iff_iff, iff_false]; omega,
        show (m + 5 = 2) = False by simp only [eq_iff_iff, iff_false]; omega,
        show (m + 5 = 1) = False by simp only [eq_iff_iff, iff_false]; omega, if_false]
      linarith
  · have hL : (exp ℚ * (1 + 8 * X + 5 * X ^ 2) : PowerSeries ℚ) =
        exp ℚ + C (8 : ℚ) * (exp ℚ * X ^ 1) + C (5 : ℚ) * (exp ℚ * X ^ 2) := by
      simp only [map_ofNat]; ring
    rw [hL, ← map_ofNat (C (R := ℚ)) 4]
    ext n
    simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_exp, coeff_mk, cos, sin,
      Algebra.algebraMap_self, RingHom.id_apply]
    rcases n with _ | _ | m
    · simp [a]
    · norm_num [a]
    · have hq : 4 * (a (m + 2) : ℚ) = 5 * ((m : ℚ) + 2) ^ 2 + 3 * ((m : ℚ) + 2) + 1
          - (-1) ^ ((m + 2) / 2) := by
        rw [← Eq1]; exact_mod_cast cf (m + 2)
      simp only [show 1 ≤ m + 1 + 1 by omega, show 2 ≤ m + 1 + 1 by omega, if_true,
        show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 + 1 - 2 = m by omega,
        show m + 1 + 1 = m + 2 by omega, Nat.factorial_succ]
      have hf : (0 : ℚ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
      push_cast
      split_ifs <;> field_simp <;> linear_combination hq
