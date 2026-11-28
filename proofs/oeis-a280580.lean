import OMAStatements.S_oeis_a280580
import Mathlib

open OMA.S_oeis_a280580

theorem split_range (h : ℕ → ℚ) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n + 1), h i =
      ∑ k ∈ Finset.range (n + 1), h (2 * k) + ∑ k ∈ Finset.range n, h (2 * k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ (fun k => h (2 * k)) (n + 1),
      Finset.sum_range_succ (fun k => h (2 * k + 1)) n]
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring]
    ring

theorem Jcoeff_even (m : ℕ) : PowerSeries.coeff (2 * m) besselJ1Div =
    (-1 : ℚ) ^ m / ((m.factorial : ℚ) * ((m + 1).factorial : ℚ)) := by
  simp [besselJ1Div, show 2 * m / 2 = m by omega]

theorem Jcoeff_odd (m : ℕ) : PowerSeries.coeff (2 * m + 1) besselJ1Div = 0 := by
  simp [besselJ1Div]

theorem key (n : ℕ) : ∑ k ∈ Finset.range (n + 1),
    PowerSeries.coeff (2 * k) besselJ1Div⁻¹ * PowerSeries.coeff (2 * (n - k)) besselJ1Div =
      if n = 0 then 1 else 0 := by
  have h0 : PowerSeries.constantCoeff besselJ1Div ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [besselJ1Div]
  have hinv := PowerSeries.inv_mul_cancel besselJ1Div h0
  have := congrArg (PowerSeries.coeff (2 * n)) hinv
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i besselJ1Div⁻¹ * PowerSeries.coeff j besselJ1Div),
    PowerSeries.coeff_one] at this
  rw [Nat.succ_eq_add_one, split_range] at this
  have hodd : ∑ k ∈ Finset.range n, PowerSeries.coeff (2 * k + 1) besselJ1Div⁻¹ *
      PowerSeries.coeff (2 * n - (2 * k + 1)) besselJ1Div = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [show 2 * n - (2 * k + 1) = 2 * (n - k - 1) + 1 by omega, Jcoeff_odd, mul_zero]
  rw [hodd, add_zero] at this
  rw [show (if n = 0 then (1 : ℚ) else 0) = if 2 * n = 0 then 1 else 0 by
    simp only [show (2 * n = 0) = (n = 0) by simp]]
  rw [← this]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [show 2 * n - 2 * k = 2 * (n - k) by omega]

theorem OMA.solution : type_of% @OMA.S_oeis_a280580.main := by
  intro n
  have hk := key n
  have hsum : ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * T n k * A238390 k =
      ((2 * n).factorial : ℚ) * (-1) ^ n * ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff (2 * k) besselJ1Div⁻¹ * PowerSeries.coeff (2 * (n - k)) besselJ1Div := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk' => ?_
    rw [Finset.mem_range] at hk'
    obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by omega⟩
    rw [show k + j - k = j by omega, Jcoeff_even]
    unfold T A238390
    rw [show 2 * (k + j) - 2 * k = 2 * j by omega, show k + j - k = j by omega]
    push_cast
    rw [Nat.cast_choose ℚ (show 2 * k ≤ 2 * (k + j) by omega), Nat.cast_choose ℚ (show j ≤ 2 * j by omega),
      show 2 * (k + j) - 2 * k = 2 * j by omega, show 2 * j - j = j by omega,
      Nat.factorial_succ j]
    push_cast
    have h1 : ((2 * k).factorial : ℚ) ≠ 0 := by positivity
    have h2 : ((2 * j).factorial : ℚ) ≠ 0 := by positivity
    have h3 : (j.factorial : ℚ) ≠ 0 := by positivity
    have h4 : ((k : ℚ) + j + 1 - k) ≠ 0 := by
      have : ((k : ℚ) + j + 1 - k) = j + 1 := by ring
      rw [this]; positivity
    have h5 : ((j : ℚ) + 1) ≠ 0 := by positivity
    rw [show ((k : ℚ) + j + 1 - k) = j + 1 by ring]
    field_simp
    have hj : ((-1 : ℚ) ^ j) * (-1) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (-(PowerSeries.coeff (2 * k) besselJ1Div⁻¹ * (-1 : ℚ) ^ k)) * hj
  rw [hsum, hk]
  split_ifs with h
  · subst h; simp
  · simp
