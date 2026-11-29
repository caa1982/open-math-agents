import OMAStatements.S_mse_3385196
import Mathlib

open OMA.S_mse_3385196

theorem OMA.solution : type_of% @OMA.S_mse_3385196.main := by
  intro S hS k h
  unfold similarity at h
  rw [Nat.gcd_one_left] at h
  push_cast at h
  have hS' : (0 : ℚ) < S := by exact_mod_cast hS
  have h1 : (1 : ℚ) + 2 * S ≠ 0 := by positivity
  have h2 : (4 * (S : ℚ) ^ 2) = k * (1 + 2 * S) := by
    rw [div_eq_iff (by positivity)] at h
    field_simp at h
    linarith
  have h3 : 4 * S ^ 2 = k * (1 + 2 * S) := by exact_mod_cast h2
  by_cases hk : k < 2 * S
  · have : (k + 1) * (1 + 2 * S) ≤ 2 * S * (1 + 2 * S) := Nat.mul_le_mul_right _ hk
    nlinarith
  · push_neg at hk
    have : 2 * S * (1 + 2 * S) ≤ k * (1 + 2 * S) := Nat.mul_le_mul_right _ hk
    nlinarith
