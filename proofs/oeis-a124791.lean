import OMAStatements.S_oeis_a124791
import Mathlib

open OMA.S_oeis_a124791
open PowerSeries

noncomputable def W (M S : ℚ⟦X⟧) (k : ℕ) : ℚ⟦X⟧ := X ^ k * S ^ (k % 2) * M ^ (k / 2)

theorem TW (M S : ℚ⟦X⟧) (n k : ℕ) : T M S n k = coeff n (W M S k) := rfl

theorem Wrec (M S : ℚ⟦X⟧) (k : ℕ) : W M S (k + 2) = X ^ 2 * (M * W M S k) := by
  unfold W
  rw [show (k + 2) % 2 = k % 2 by omega, show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ M, pow_add]
  ring

theorem Wz (M S : ℚ⟦X⟧) (n k : ℕ) (h : n < k) : coeff n (W M S k) = 0 := by
  unfold W
  rw [mul_assoc, coeff_X_pow_mul', if_neg (by omega)]

theorem aext (M S : ℚ⟦X⟧) (n N : ℕ) (h : n ≤ N) :
    a M S n = ∑ k ∈ Finset.range (N + 1), coeff n (W M S k) := by
  unfold a
  simp only [TW]
  apply Finset.sum_subset
  · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
  · intro k hk hk'
    simp only [Finset.mem_range] at hk hk'
    exact Wz M S n k (by omega)

theorem hG (M S : ℚ⟦X⟧) : mk (a M S) * (1 - X ^ 2 * M) = 1 + X * S := by
  have e : mk (a M S) * (1 - X ^ 2 * M) = mk (a M S) - X ^ 2 * (M * mk (a M S)) := by ring
  rw [e]
  ext n
  rw [map_sub, coeff_mk, coeff_X_pow_mul']
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rw [if_neg (by omega), sub_zero]
    interval_cases n
    · simp [a, T]
    · simp only [a, TW, Finset.sum_range_succ, Finset.sum_range_zero, W]
      simp [coeff_succ_X_mul]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [if_pos (by omega), show m + 2 - 2 = m by omega]
    have h1 : coeff m (M * mk (a M S)) = coeff m (M * ∑ k ∈ Finset.range (m + 1), W M S k) := by
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp2 : p.2 ≤ m := by
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        omega
      rw [coeff_mk, aext M S p.2 m hp2, map_sum]
    rw [h1, Finset.mul_sum, map_sum]
    have h2 : ∀ k, coeff m (M * W M S k) = coeff (m + 2) (W M S (k + 2)) := by
      intro k
      rw [Wrec, coeff_X_pow_mul', if_pos (by omega), show m + 2 - 2 = m by omega]
    simp only [h2]
    rw [aext M S (m + 2) (m + 2) le_rfl, Finset.sum_range_succ', Finset.sum_range_succ']
    have w0 : W M S 0 = 1 := by simp [W]
    have w1 : W M S 1 = X * S := by simp [W]
    simp only [zero_add, w0, w1, map_add]
    ring

theorem cU2 (H : ℚ⟦X⟧) (k : ℕ) : coeff k (X * d⁄dX ℚ H) = (k : ℚ) * coeff k H := by
  rcases k with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem hQG (Q M S : ℚ⟦X⟧) (hQ : Q ^ 2 = 1 - 2 * X - 3 * X ^ 2) (h0 : coeff 0 Q = 1)
    (hM : (1 - X + Q) * M = 2) (hS : 2 * X * (1 + X) * S = 1 + X - Q) :
    X * (1 + X) * mk (a M S) = 1 - Q := by
  have hg := hG M S
  set G := mk (a M S)
  have hK : (2 * (1 + X) * (1 - X - 2 * X ^ 2 + Q)) * (X * (1 + X) * G) =
      (2 * (1 + X) * (1 - X - 2 * X ^ 2 + Q)) * (1 - Q) := by
    linear_combination (2 * X * (1 + X) ^ 2 * (1 - X + Q)) * hg + (2 * X ^ 3 * (1 + X) ^ 2 * G) * hM +
      (X * (1 + X) * (1 - X + Q)) * hS + ((1 + X) * (2 - X)) * hQ
  have hK0 : (2 * (1 + X) * (1 - X - 2 * X ^ 2 + Q) : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have hq0 : constantCoeff Q = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact h0
    have := congrArg constantCoeff h
    simp [hq0] at this
    rw [map_ofNat] at this
    norm_num at this
  exact mul_left_cancel₀ hK0 hK

theorem odeG (Q M S : ℚ⟦X⟧) (hQ : Q ^ 2 = 1 - 2 * X - 3 * X ^ 2) (h0 : coeff 0 Q = 1)
    (hM : (1 - X + Q) * M = 2) (hS : 2 * X * (1 + X) * S = 1 + X - Q) :
    (1 - X - 5 * X ^ 2 - 3 * X ^ 3) * (X * d⁄dX ℚ (mk (a M S))) +
      (1 + X - 3 * X ^ 2 - 3 * X ^ 3) * mk (a M S) - (1 + 3 * X) = 0 := by
  have hq := hQG Q M S hQ h0 hM hS
  set G := mk (a M S)
  have d2 : d⁄dX ℚ (2 : ℚ⟦X⟧) = 0 := by rw [← map_ofNat C 2]; exact derivative_C
  have d3 : d⁄dX ℚ (3 : ℚ⟦X⟧) = 0 := by rw [← map_ofNat C 3]; exact derivative_C
  have hD := congrArg (d⁄dX ℚ) hq
  have hQd := congrArg (d⁄dX ℚ) hQ
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, map_add, map_one, derivative_X,
    smul_eq_mul, map_zero, derivative_one, d2, d3] at hD hQd
  have s1 : 2 * (1 - 2 * X - 3 * X ^ 2) * d⁄dX ℚ Q + (2 + 6 * X) * Q = 0 := by
    linear_combination Q * hQd - 2 * d⁄dX ℚ Q * hQ
  have s2 : (2 : ℚ⟦X⟧) * ((1 - X - 5 * X ^ 2 - 3 * X ^ 3) * (X * d⁄dX ℚ G) +
      (1 + X - 3 * X ^ 2 - 3 * X ^ 3) * G - (1 + 3 * X)) = 0 := by
    linear_combination (-1 : ℚ⟦X⟧) * s1 + 2 * (1 - 2 * X - 3 * X ^ 2) * hD + (2 + 6 * X) * hq
  have h2 : (2 : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    rw [← map_ofNat C 2, coeff_C] at this
    norm_num at this
  exact (mul_eq_zero.mp s2).resolve_left h2

theorem OMA.solution : type_of% @OMA.S_oeis_a124791.main := by
  intro Q M S hQ h0 hM hS n hn
  have E := odeG Q M S hQ h0 hM hS
  set G := mk (a M S) with hGd
  set U := X * d⁄dX ℚ G with hU
  have key : U - U * X ^ 1 - C (5 : ℚ) * (U * X ^ 2) - C (3 : ℚ) * (U * X ^ 3) + G + G * X ^ 1 -
      C (3 : ℚ) * (G * X ^ 2) - C (3 : ℚ) * (G * X ^ 3) - 1 - C (3 : ℚ) * X ^ 1 = 0 := by
    simp only [map_ofNat]
    linear_combination E
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have c := congrArg (coeff (m + 3)) key
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, map_zero, coeff_one,
    show 1 ≤ m + 3 by omega, show 2 ≤ m + 3 by omega, show 3 ≤ m + 3 by omega, if_true,
    show m + 3 ≠ 1 by omega, show m + 3 ≠ 0 by omega, if_false, show m + 3 - 1 = m + 2 by omega,
    show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, hU, cU2, hGd, coeff_mk, coeff_C, show m + 2 ≠ 0 by omega] at c
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
  push_cast at c ⊢
  linear_combination c
