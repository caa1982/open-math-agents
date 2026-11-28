import OMAStatements.S_oeis_a261058
import Mathlib

open OMA.S_oeis_a261058
open PowerSeries

theorem cU (H : ℚ⟦X⟧) (k : ℕ) : coeff (k + 1) (X * d⁄dX ℚ H) = ((k : ℚ) + 1) * coeff (k + 1) H := by
  rw [coeff_succ_X_mul, coeff_derivative]; ring

theorem ode (S F g H : ℚ⟦X⟧) (hS : S ^ 2 = 1 - 4 * X * (1 - X ^ 2)) (hF : F * S = 1)
    (hg : 2 * (1 - X ^ 2) * (X * g) = 1 - S) (hH : H = F * (X * g)) :
    4 * (1 - 4 * X * (1 - X ^ 2)) * (1 - X ^ 2) * d⁄dX ℚ H +
      (2 * (-4 + 12 * X ^ 2) * (1 - X ^ 2) - 8 * (1 - 4 * X * (1 - X ^ 2)) * X) * H +
      (-4 + 12 * X ^ 2) = 0 := by
  have h1 : 2 * (1 - X ^ 2) * H = F - 1 := by
    rw [hH]; linear_combination F * hg - hF
  have h2 : F ^ 2 * (1 - 4 * X * (1 - X ^ 2)) = 1 := by
    linear_combination (-F ^ 2) * hS + (F * S + 1) * hF
  have hF0 : F ≠ 0 := by
    intro h; rw [h, zero_mul] at hF; exact zero_ne_one hF
  have d4 : d⁄dX ℚ (4 : ℚ⟦X⟧) = 0 := by
    rw [← map_ofNat C 4]; exact derivative_C
  have d2 : d⁄dX ℚ (2 : ℚ⟦X⟧) = 0 := by
    rw [← map_ofNat C 2]; exact derivative_C
  have h3 := congrArg (d⁄dX ℚ) h2
  have h4 := congrArg (d⁄dX ℚ) h1
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, map_one, map_ofNat,
    derivative_X, smul_eq_mul, map_zero, derivative_one, d4, d2] at h3 h4
  have h5 : F * (F * (-4 + 12 * X ^ 2) + 2 * (1 - 4 * X * (1 - X ^ 2)) * d⁄dX ℚ F) = 0 := by
    linear_combination h3
  have h6 : F * (-4 + 12 * X ^ 2) + 2 * (1 - 4 * X * (1 - X ^ 2)) * d⁄dX ℚ F = 0 :=
    (mul_eq_zero.mp h5).resolve_left hF0
  linear_combination h6 + 2 * (1 - 4 * X * (1 - X ^ 2)) * h4 + (-4 + 12 * X ^ 2) * h1

theorem cU2 (H : ℚ⟦X⟧) (k : ℕ) : coeff k (X * d⁄dX ℚ H) = (k : ℚ) * coeff k H := by
  rcases k with _ | k
  · simp
  · rw [cU]; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a261058.main := by
  intro S F g H hS _ hF hg hH n hn
  have E := ode S F g H hS hF hg hH
  set U := X * d⁄dX ℚ H with hU
  have key4 : (4 : ℚ⟦X⟧) * (U + U * X ^ 1 - C (21 : ℚ) * (U * X ^ 2) + C (3 : ℚ) * (U * X ^ 3) +
      C (40 : ℚ) * (U * X ^ 4) - C (4 : ℚ) * (U * X ^ 5) - C (20 : ℚ) * (U * X ^ 6) -
      C (2 : ℚ) * (H * X ^ 1) - C (12 : ℚ) * (H * X ^ 2) + C (6 : ℚ) * (H * X ^ 3) +
      C (80 : ℚ) * (H * X ^ 4) - C (14 : ℚ) * (H * X ^ 5) - C (70 : ℚ) * (H * X ^ 6) -
      X ^ 1 - C (5 : ℚ) * X ^ 2 + C (3 : ℚ) * X ^ 3 + C (15 : ℚ) * X ^ 4) = 0 := by
    simp only [map_ofNat, hU]
    linear_combination X * (1 + 5 * X) * E
  have h4 : (4 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    rw [← map_ofNat C 4, coeff_C] at this
    norm_num at this
  have key := (mul_eq_zero.mp key4).resolve_left h4
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have c := congrArg (coeff (m + 7)) key
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, map_zero,
    show 1 ≤ m + 7 by omega, show 2 ≤ m + 7 by omega, show 3 ≤ m + 7 by omega,
    show 4 ≤ m + 7 by omega, show 5 ≤ m + 7 by omega, show 6 ≤ m + 7 by omega, if_true,
    show m + 7 ≠ 1 by omega, if_false, show m + 7 - 1 = m + 6 by omega,
    show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega,
    show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega,
    show m + 7 - 6 = m + 1 by omega, hU, cU2, coeff_C, show m + 5 ≠ 0 by omega,
    show m + 4 ≠ 0 by omega, show m + 3 ≠ 0 by omega] at c
  rw [show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega,
    show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega,
    show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
  push_cast at c ⊢
  linear_combination c
