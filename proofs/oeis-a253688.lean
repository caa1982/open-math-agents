import OMAStatements.S_oeis_a253688
import Mathlib

open OMA.S_oeis_a253688
open PowerSeries

lemma d_odd (k : ℕ) : d (2 * k + 9) = 7 := by
  unfold d; split_ifs <;> omega

lemma d_even (k : ℕ) : d (2 * k + 10) = 5 := by
  unfold d; split_ifs <;> omega

lemma bcf : ∀ k : ℕ, (b (2 * k + 7) : ℤ) = 12 * k + 30 ∧ (b (2 * k + 8) : ℤ) = 12 * k + 35
  | 0 => by decide
  | k + 1 => by
    obtain ⟨_, h2⟩ := bcf k
    have e1 : b (2 * k + 9) = b (2 * k + 8) + d (2 * k + 9) := rfl
    have e2 : b (2 * k + 10) = b (2 * k + 9) + d (2 * k + 10) := rfl
    rw [d_odd] at e1
    rw [d_even] at e2
    rw [show 2 * (k + 1) + 7 = 2 * k + 9 by ring, show 2 * (k + 1) + 8 = 2 * k + 10 by ring]
    push_cast
    constructor <;> omega

lemma acf : ∀ k : ℕ, 4 * (a (2 * k + 6) : ℤ) = 52 - 38 * (2 * k + 6) + 12 * (2 * k + 6) ^ 2 ∧
    4 * (a (2 * k + 7) : ℤ) = 54 - 38 * (2 * k + 7) + 12 * (2 * k + 7) ^ 2
  | 0 => by decide
  | k + 1 => by
    obtain ⟨_, h2⟩ := acf k
    have e1 : a (2 * k + 8) = a (2 * k + 7) + b (2 * k + 8) := rfl
    have e2 : a (2 * k + 9) = a (2 * k + 8) + b (2 * k + 9) := rfl
    have hb1 := (bcf k).2
    have hb2 := (bcf (k + 1)).1
    rw [show 2 * (k + 1) + 7 = 2 * k + 9 by ring] at hb2
    rw [show 2 * (k + 1) + 6 = 2 * k + 8 by ring, show 2 * (k + 1) + 7 = 2 * k + 9 by ring]
    push_cast at *
    constructor
    · rw [e1]; push_cast; linear_combination h2 + 4 * hb1
    · rw [e2, e1]; push_cast; linear_combination h2 + 4 * hb1 + 4 * hb2

lemma cf (n : ℕ) (hn : 5 < n) : 4 * (a n : ℤ) = 53 - (-1) ^ n - 38 * n + 12 * n ^ 2 := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 6 ∨ n = 2 * k + 7 := ⟨(n - 6) / 2, by omega⟩
  · rw [(acf k).1]; push_cast
    rw [show (-1 : ℤ) ^ (2 * k + 6) = 1 by rw [pow_add, pow_mul]; norm_num]
    ring
  · rw [(acf k).2]; push_cast
    rw [show (-1 : ℤ) ^ (2 * k + 7) = -1 by rw [pow_add, pow_mul]; norm_num]
    ring

lemma rec4 (m : ℕ) (hm : 5 < m) :
    (a (m + 4) : ℤ) = 2 * a (m + 3) - 2 * a (m + 1) + a m := by
  have h0 := cf m hm
  have h1 := cf (m + 1) (by omega)
  have h3 := cf (m + 3) (by omega)
  have h4 := cf (m + 4) (by omega)
  have : 4 * ((a (m + 4) : ℤ) - (2 * a (m + 3) - 2 * a (m + 1) + a m)) = 0 := by
    push_cast at *
    linear_combination h4 - 2 * h3 + 2 * h1 - h0
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a253688.main := by
  refine ⟨cf, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 3 = m + 1 by omega,
      show m + 4 - 4 = m by omega]
    exact rec4 m (by omega)
  · have hL : (PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X + 1)) : PowerSeries ℤ) =
        PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 4
        - C (2 : ℤ) * (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 3)
        + C (2 : ℤ) * (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 1)
        - PowerSeries.mk (fun n => (a n : ℤ)) := by
      simp only [map_ofNat]; ring
    have hR : (-(X * (2 * X ^ 8 - 2 * X ^ 7 - 2 * X ^ 6 + 2 * X ^ 5 + 4 * X ^ 4 + 3 * X ^ 3 +
        2 * X ^ 2 + 2 * X + 1)) : PowerSeries ℤ) =
        C (-2 : ℤ) * X ^ 9 + C (2 : ℤ) * X ^ 8 + C (2 : ℤ) * X ^ 7 - C (2 : ℤ) * X ^ 6
        - C (4 : ℤ) * X ^ 5 - C (3 : ℤ) * X ^ 4 - C (2 : ℤ) * X ^ 3 - C (2 : ℤ) * X ^ 2
        - C (1 : ℤ) * X ^ 1 := by
      simp only [map_neg, map_ofNat, map_one]; ring
    rw [hL, hR]
    ext n
    simp only [map_sub, map_add]
    simp only [coeff_C_mul_X_pow]
    simp only [coeff_mul_X_pow', coeff_C_mul, coeff_mk]
    rcases Nat.lt_or_ge n 10 with h | h
    · interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
      have := rec4 (m + 6) (by omega)
      simp only [show 4 ≤ m + 10 by omega, show 3 ≤ m + 10 by omega, show 1 ≤ m + 10 by omega,
        if_true, show m + 10 - 4 = m + 6 by omega, show m + 10 - 3 = m + 7 by omega,
        show m + 10 - 1 = m + 9 by omega, show m + 6 + 4 = m + 10 by omega,
        show m + 6 + 3 = m + 9 by omega, show m + 6 + 1 = m + 7 by omega] at this ⊢
      simp only [show (m + 10 = 9) = False by simp only [eq_iff_iff, iff_false]; omega,
        show (m + 10 = 8) = False by simp only [eq_iff_iff, iff_false]; omega,
        show (m + 10 = 7) = False by simp only [eq_iff_iff, iff_false]; omega,
        show (m + 10 = 6) = False by simp only [eq_iff_iff, iff_false]; omega,
        show (m + 10 = 5) = False by simp only [eq_iff_iff, iff_false]; omega,
        show (m + 10 = 4) = False by simp only [eq_iff_iff, iff_false]; omega,
        show (m + 10 = 3) = False by simp only [eq_iff_iff, iff_false]; omega,
        show (m + 10 = 2) = False by simp only [eq_iff_iff, iff_false]; omega,
        show (m + 10 = 1) = False by simp only [eq_iff_iff, iff_false]; omega, if_false]
      linarith
