import OMAStatements.S_oeis_a230548
import Mathlib

open OMA.S_oeis_a230548

theorem hcol (n : ℕ) (hn : 2 ≤ n) : col n = n / 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · omega
      · rfl
    · rw [col, ih h]
      split_ifs with h1 <;> omega

theorem hrow (n : ℕ) : row n = n / 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [row, ih]
    split_ifs with h1 <;> omega

def F (n : ℕ) : ℕ := if n < 2 then 0 else n / 2 * (n / 3) + if n % 2 * (n % 3) ≠ 0 then 1 else 0

theorem haF : a = F := by
  funext n
  unfold a F
  split_ifs with h <;> first | rfl | rw [hcol n (by omega), hrow]

theorem hF (q s : ℕ) (hs : 2 ≤ s) : (F (6 * q + s) : ℚ) =
    ((3 * q + s / 2 : ℕ) : ℚ) * ((2 * q + s / 3 : ℕ) : ℚ) +
      (if s % 2 * (s % 3) ≠ 0 then 1 else 0) := by
  unfold F
  rw [if_neg (by omega), show (6 * q + s) / 2 = 3 * q + s / 2 by omega,
    show (6 * q + s) / 3 = 2 * q + s / 3 by omega, show (6 * q + s) % 2 = s % 2 by omega,
    show (6 * q + s) % 3 = s % 3 by omega]
  push_cast
  split_ifs <;> simp

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a230548.main := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp), haF]
  have hL : (PowerSeries.mk (fun n => (F n : ℚ)) * ((1 + X ^ 3) * (1 - X ^ 3) ^ 2 * (1 - X ^ 2)) :
      PowerSeries ℚ) = PowerSeries.mk (fun n => (F n : ℚ)) - PowerSeries.mk (fun n => (F n : ℚ)) * X ^ 2
      - PowerSeries.mk (fun n => (F n : ℚ)) * X ^ 3 + PowerSeries.mk (fun n => (F n : ℚ)) * X ^ 5
      - PowerSeries.mk (fun n => (F n : ℚ)) * X ^ 6 + PowerSeries.mk (fun n => (F n : ℚ)) * X ^ 8
      + PowerSeries.mk (fun n => (F n : ℚ)) * X ^ 9 - PowerSeries.mk (fun n => (F n : ℚ)) * X ^ 11 := by
    ring
  have hR : (X ^ 2 * (X ^ 10 + X ^ 8 + 2 * X ^ 5 + 3 * X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + X) :
      PowerSeries ℚ) = X ^ 3 * C (1 : ℚ) + X ^ 4 * C (2 : ℚ) + X ^ 5 * C (2 : ℚ) + X ^ 6 * C (3 : ℚ)
      + X ^ 7 * C (2 : ℚ) + X ^ 10 * C (1 : ℚ) + X ^ 12 * C (1 : ℚ) := by
    simp only [map_ofNat, map_one]; ring
  rw [hL, hR]
  ext m
  simp only [map_sub, map_add, coeff_mul_X_pow', coeff_mk, coeff_X_pow_mul', coeff_C]
  rcases Nat.lt_or_ge m 13 with hm | hm
  · interval_cases m <;> norm_num [F]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ m = 6 * q + (r + 13) :=
    ⟨(m - 13) / 6, (m - 13) % 6, Nat.mod_lt _ (by norm_num), by omega⟩
  have e : ∀ j, j ≤ 11 → 6 * q + (r + 13) - j = 6 * q + (r + 13 - j) := by intros; omega
  simp only [e 2 (by norm_num), e 3 (by norm_num), e 5 (by norm_num), e 6 (by norm_num),
    e 8 (by norm_num), e 9 (by norm_num), e 11 (by norm_num)]
  have c1 : ∀ j, j ≤ 12 → (j ≤ 6 * q + (r + 13)) = True := by intros; simp; omega
  have c2 : ∀ j, j ≤ 12 → (6 * q + (r + 13) - j = 0) = False := by intros; simp; omega
  simp only [c1 2 (by norm_num), c1 3 (by norm_num), c1 4 (by norm_num), c1 5 (by norm_num),
    c1 6 (by norm_num), c1 7 (by norm_num), c1 8 (by norm_num), c1 9 (by norm_num),
    c1 10 (by norm_num), c1 11 (by norm_num), c1 12 (by norm_num),
    c2 3 (by norm_num), c2 4 (by norm_num), c2 5 (by norm_num), c2 6 (by norm_num),
    c2 7 (by norm_num), c2 10 (by norm_num), c2 12 (by norm_num), ↓reduceIte]
  interval_cases r <;>
  · simp only [Nat.reduceAdd, Nat.reduceSub]
    simp (disch := norm_num) only [hF]
    norm_num
    try ring
