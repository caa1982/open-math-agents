import OMAStatements.S_oeis_a267688
import Mathlib

open OMA.S_oeis_a267688 PowerSeries

lemma a267688_step (t : ℕ) (i : ℤ) :
    state (t + 1) i = eca 199 (state t (i - 1)) (state t i) (state t (i + 1)) := rfl

lemma a267688_s1 (i : ℤ) : state 1 i = if i = 1 then false else true := by
  rw [a267688_step]
  simp only [state]
  by_cases h : -1 ≤ i ∧ i ≤ 1
  · obtain ⟨h1, h2⟩ := h
    interval_cases i <;> decide
  · rw [if_neg (show ¬ i = 1 by omega), decide_eq_false (show ¬ (i - 1 = 0) by omega),
      decide_eq_false (show ¬ (i = 0) by omega), decide_eq_false (show ¬ (i + 1 = 0) by omega)]
    decide

lemma a267688_s (m : ℕ) : ∀ i : ℤ, state (m + 1) i =
    if 1 ≤ i ∧ i ≤ (m : ℤ) + 1 ∧ (i % 2 = 1 ∨ i = (m : ℤ) + 1) then false else true := by
  induction m with
  | zero =>
    intro i
    rw [a267688_s1]
    push_cast
    split_ifs <;> first | rfl | omega
  | succ m ih =>
    intro i
    rw [a267688_step, ih, ih, ih]
    push_cast
    split_ifs <;> first | decide | omega

def a267688_T (n k : ℕ) : ℕ := if state n ((k : ℤ) - (n : ℤ)) then 10 ^ (2 * n - k) else 0

lemma a267688_a (n : ℕ) : a n = ∑ k ∈ Finset.range (2 * n + 1), a267688_T n k := rfl

lemma a267688_shift (m k : ℕ) (hk : k < 2 * (m + 1)) : a267688_T (m + 2) (k + 1) = 10 * a267688_T (m + 1) k := by
  unfold a267688_T
  rw [a267688_s (m + 1), a267688_s m]
  have e : ((k + 1 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ) = (k : ℤ) - ((m + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, show 2 * (m + 2) - (k + 1) = (2 * (m + 1) - k) + 1 by omega, pow_succ]
  have c : ((1 ≤ (k : ℤ) - ((m + 1 : ℕ) : ℤ) ∧ (k : ℤ) - ((m + 1 : ℕ) : ℤ) ≤ ((m + 1 : ℕ) : ℤ) + 1 ∧
      (((k : ℤ) - ((m + 1 : ℕ) : ℤ)) % 2 = 1 ∨ (k : ℤ) - ((m + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1)) ↔
      (1 ≤ (k : ℤ) - ((m + 1 : ℕ) : ℤ) ∧ (k : ℤ) - ((m + 1 : ℕ) : ℤ) ≤ (m : ℤ) + 1 ∧
      (((k : ℤ) - ((m + 1 : ℕ) : ℤ)) % 2 = 1 ∨ (k : ℤ) - ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1))) := by
    push_cast; omega
  by_cases h : (1 ≤ (k : ℤ) - ((m + 1 : ℕ) : ℤ) ∧ (k : ℤ) - ((m + 1 : ℕ) : ℤ) ≤ (m : ℤ) + 1 ∧
      (((k : ℤ) - ((m + 1 : ℕ) : ℤ)) % 2 = 1 ∨ (k : ℤ) - ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1))
  · rw [if_pos h, if_pos (c.2 h)]; simp
  · rw [if_neg h, if_neg (fun h' => h (c.1 h'))]; simp; ring

lemma a267688_first (m : ℕ) : a267688_T (m + 2) 0 = 10 ^ (2 * m + 4) := by
  unfold a267688_T
  rw [a267688_s (m + 1)]
  split_ifs with h1 h2 <;> first | (exfalso; push_cast at *; omega) | (simp at *; done) | (congr 1)

lemma a267688_last (m : ℕ) : a267688_T (m + 2) (2 * (m + 1) + 2) = 0 := by
  unfold a267688_T
  rw [a267688_s (m + 1)]
  split_ifs with h1 h2 <;> first | (exfalso; push_cast at *; omega) | rfl | simp at *

lemma a267688_last' (m : ℕ) : a267688_T (m + 1) (2 * (m + 1)) = 0 := by
  unfold a267688_T
  rw [a267688_s m]
  split_ifs with h1 h2 <;> first | (exfalso; push_cast at *; omega) | rfl | simp at *

lemma a267688_mid (m : ℕ) : a267688_T (m + 2) (2 * (m + 1) + 1) = if m % 2 = 1 then 10 else 0 := by
  unfold a267688_T
  rw [a267688_s (m + 1), show 2 * (m + 2) - (2 * (m + 1) + 1) = 1 by omega, pow_one]
  split_ifs with h1 h2 h3 <;> first | (exfalso; push_cast at *; omega) | rfl | simp at *

lemma a267688_succ (m : ℕ) : a (m + 2) = 10 ^ (2 * m + 4) + 10 * a (m + 1) +
    (if m % 2 = 1 then 10 else 0) := by
  rw [a267688_a, a267688_a, show 2 * (m + 2) + 1 = (2 * (m + 1) + 2) + 1 by omega, Finset.sum_range_succ',
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ (n := 2 * (m + 1))]
  have hs : ∑ k ∈ Finset.range (2 * (m + 1)), a267688_T (m + 2) (k + 1) =
      10 * ∑ k ∈ Finset.range (2 * (m + 1)), a267688_T (m + 1) k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k hk => a267688_shift m k (Finset.mem_range.mp hk))
  rw [hs, a267688_first, a267688_last, a267688_last', a267688_mid]
  ring

lemma a267688_a1 : a 1 = 10 ^ 2 + 10 := by
  rw [a267688_a]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, a267688_T, a267688_s 0]
  norm_num

lemma a267688_E (m : ℕ) : ((if m % 2 = 1 then 10 else 0 : ℕ) : ℤ) = 5 * (1 - (-1) ^ m) := by
  rcases Nat.even_or_odd m with h | h
  · rw [h.neg_one_pow, if_neg (by rcases h with ⟨k, hk⟩; omega)]; norm_num
  · rw [h.neg_one_pow, if_pos (by rcases h with ⟨k, hk⟩; omega)]; norm_num

lemma a267688_closed (m : ℕ) :
    99 * (a (m + 1) : ℤ) = 110 * 10 ^ (2 * m + 2) - 10 ^ (m + 2) - 55 - 45 * (-1) ^ (m + 1) := by
  induction m with
  | zero => rw [a267688_a1]; norm_num
  | succ m ih =>
    have hs := congrArg (fun x : ℕ => (x : ℤ)) (a267688_succ m)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hs
    rw [a267688_E] at hs
    rw [show m + 1 + 1 = m + 2 by omega]
    linear_combination 99 * hs + 10 * ih

lemma a267688_rec (m : ℕ) : (a (m + 5) : ℤ) = 110 * a (m + 4) - 999 * a (m + 3) - 110 * a (m + 2) +
    1000 * a (m + 1) := by
  have h0 := a267688_closed m
  have h1 := a267688_closed (m + 1)
  have h2 := a267688_closed (m + 2)
  have h3 := a267688_closed (m + 3)
  have h4 := a267688_closed (m + 4)
  simp only [show m + 1 + 1 = m + 2 by omega, show m + 2 + 1 = m + 3 by omega,
    show m + 3 + 1 = m + 4 by omega, show m + 4 + 1 = m + 5 by omega] at h1 h2 h3 h4
  have : 99 * (a (m + 5) : ℤ) = 99 * (110 * a (m + 4) - 999 * a (m + 3) - 110 * a (m + 2) +
      1000 * a (m + 1)) := by
    linear_combination h4 - 110 * h3 + 999 * h2 + 110 * h1 - 1000 * h0
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a267688.main := by
  have ha0 : a 0 = 1 := by simp [a267688_a, a267688_T, state]
  have ha1 : (a 1 : ℤ) = 110 := by rw [a267688_a1]; norm_num
  have ha2 : (a 2 : ℤ) = 11100 := by
    have := a267688_closed 1; norm_num at this; linarith
  have ha3 : (a 3 : ℤ) = 1111010 := by
    have := a267688_closed 2; norm_num at this; linarith
  have ha4 : (a 4 : ℤ) = 111110100 := by
    have := a267688_closed 3; norm_num at this; linarith
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
    exact a267688_rec m
  · have hq : ∀ F : PowerSeries ℤ, F * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 - 100 * X)) =
        F - F * X ^ 1 * C (110 : ℤ) + F * X ^ 2 * C (999 : ℤ) + F * X ^ 3 * C (110 : ℤ) -
          F * X ^ 4 * C (1000 : ℤ) := by
      intro F; simp only [map_ofNat]; ring
    have hr : (1 - X ^ 2 + 10 * X ^ 3 - 1000 * X ^ 4 : PowerSeries ℤ) =
        1 - X ^ 2 + X ^ 3 * C (10 : ℤ) - X ^ 4 * C (1000 : ℤ) := by
      simp only [map_ofNat]; ring
    rw [hq, hr]
    ext n
    simp only [map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X_pow]
    by_cases hn : n < 5
    · interval_cases n <;> simp [ha0, ha1, ha2, ha3, ha4]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
        show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, a267688_rec m]
      simp only [if_pos (show 1 ≤ m + 5 by omega), if_pos (show 2 ≤ m + 5 by omega),
        if_pos (show 3 ≤ m + 5 by omega), if_pos (show 4 ≤ m + 5 by omega),
        if_neg (show m + 5 ≠ 0 by omega), if_neg (show m + 5 ≠ 2 by omega),
        if_neg (show m + 5 ≠ 3 by omega), if_neg (show m + 5 ≠ 4 by omega)]
      ring
