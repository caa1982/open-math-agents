import OMAStatements.S_oeis_a267689
import Mathlib

open OMA.S_oeis_a267689 PowerSeries

lemma a267689_step (t : ℕ) (i : ℤ) :
    state (t + 1) i = eca 199 (state t (i - 1)) (state t i) (state t (i + 1)) := rfl

lemma a267689_s1 (i : ℤ) : state 1 i = if i = 1 then false else true := by
  rw [a267689_step]
  simp only [state]
  by_cases h : -1 ≤ i ∧ i ≤ 1
  · obtain ⟨h1, h2⟩ := h
    interval_cases i <;> decide
  · rw [if_neg (show ¬ i = 1 by omega), decide_eq_false (show ¬ (i - 1 = 0) by omega),
      decide_eq_false (show ¬ (i = 0) by omega), decide_eq_false (show ¬ (i + 1 = 0) by omega)]
    decide

lemma a267689_s (m : ℕ) : ∀ i : ℤ, state (m + 1) i =
    if 1 ≤ i ∧ i ≤ (m : ℤ) + 1 ∧ (i % 2 = 1 ∨ i = (m : ℤ) + 1) then false else true := by
  induction m with
  | zero =>
    intro i
    rw [a267689_s1]
    push_cast
    split_ifs <;> first | rfl | omega
  | succ m ih =>
    intro i
    rw [a267689_step, ih, ih, ih]
    push_cast
    split_ifs <;> first | decide | omega

def a267689_T (n k : ℕ) : ℕ := if state n ((k : ℤ) - (n : ℤ)) then 2 ^ (2 * n - k) else 0

lemma a267689_a (n : ℕ) : a n = ∑ k ∈ Finset.range (2 * n + 1), a267689_T n k := rfl

lemma a267689_shift (m k : ℕ) (hk : k < 2 * (m + 1)) : a267689_T (m + 2) (k + 1) = 2 * a267689_T (m + 1) k := by
  unfold a267689_T
  rw [a267689_s (m + 1), a267689_s m]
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

lemma a267689_first (m : ℕ) : a267689_T (m + 2) 0 = 2 ^ (2 * m + 4) := by
  unfold a267689_T
  rw [a267689_s (m + 1)]
  split_ifs with h1 h2 <;> first | (exfalso; push_cast at *; omega) | (simp at *; done) | (congr 1)

lemma a267689_last (m : ℕ) : a267689_T (m + 2) (2 * (m + 1) + 2) = 0 := by
  unfold a267689_T
  rw [a267689_s (m + 1)]
  split_ifs with h1 h2 <;> first | (exfalso; push_cast at *; omega) | rfl | simp at *

lemma a267689_last' (m : ℕ) : a267689_T (m + 1) (2 * (m + 1)) = 0 := by
  unfold a267689_T
  rw [a267689_s m]
  split_ifs with h1 h2 <;> first | (exfalso; push_cast at *; omega) | rfl | simp at *

lemma a267689_mid (m : ℕ) : a267689_T (m + 2) (2 * (m + 1) + 1) = if m % 2 = 1 then 2 else 0 := by
  unfold a267689_T
  rw [a267689_s (m + 1), show 2 * (m + 2) - (2 * (m + 1) + 1) = 1 by omega, pow_one]
  split_ifs with h1 h2 h3 <;> first | (exfalso; push_cast at *; omega) | rfl | simp at *

lemma a267689_succ (m : ℕ) : a (m + 2) = 2 ^ (2 * m + 4) + 2 * a (m + 1) +
    (if m % 2 = 1 then 2 else 0) := by
  rw [a267689_a, a267689_a, show 2 * (m + 2) + 1 = (2 * (m + 1) + 2) + 1 by omega, Finset.sum_range_succ',
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ (n := 2 * (m + 1))]
  have hs : ∑ k ∈ Finset.range (2 * (m + 1)), a267689_T (m + 2) (k + 1) =
      2 * ∑ k ∈ Finset.range (2 * (m + 1)), a267689_T (m + 1) k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k hk => a267689_shift m k (Finset.mem_range.mp hk))
  rw [hs, a267689_first, a267689_last, a267689_last', a267689_mid]
  ring

lemma a267689_a1 : a 1 = 2 ^ 2 + 2 := by
  rw [a267689_a]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, a267689_T, a267689_s 0]
  norm_num

lemma a267689_E (m : ℕ) : ((if m % 2 = 1 then 2 else 0 : ℕ) : ℤ) = 1 - (-1) ^ m := by
  rcases Nat.even_or_odd m with h | h
  · rw [h.neg_one_pow, if_neg (by rcases h with ⟨k, hk⟩; omega)]; norm_num
  · rw [h.neg_one_pow, if_pos (by rcases h with ⟨k, hk⟩; omega)]; norm_num

lemma a267689_closed (m : ℕ) :
    3 * (a (m + 1) : ℤ) = -3 - (-1) ^ (m + 1) - 2 ^ (m + 2) + 3 * 2 ^ (2 * m + 3) := by
  induction m with
  | zero => rw [a267689_a1]; norm_num
  | succ m ih =>
    have hs := congrArg (fun x : ℕ => (x : ℤ)) (a267689_succ m)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hs
    rw [a267689_E] at hs
    rw [show m + 1 + 1 = m + 2 by omega]
    linear_combination 3 * hs + 2 * ih

lemma a267689_rec (m : ℕ) : (a (m + 5) : ℤ) = 6 * a (m + 4) - 7 * a (m + 3) - 6 * a (m + 2) +
    8 * a (m + 1) := by
  have h0 := a267689_closed m
  have h1 := a267689_closed (m + 1)
  have h2 := a267689_closed (m + 2)
  have h3 := a267689_closed (m + 3)
  have h4 := a267689_closed (m + 4)
  simp only [show m + 1 + 1 = m + 2 by omega, show m + 2 + 1 = m + 3 by omega,
    show m + 3 + 1 = m + 4 by omega, show m + 4 + 1 = m + 5 by omega] at h1 h2 h3 h4
  have : 3 * (a (m + 5) : ℤ) = 3 * (6 * a (m + 4) - 7 * a (m + 3) - 6 * a (m + 2) +
      8 * a (m + 1)) := by
    linear_combination h4 - 6 * h3 + 7 * h2 + 6 * h1 - 8 * h0
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a267689.main := by
  have ha0 : a 0 = 1 := by simp [a267689_a, a267689_T, state]
  have ha1 : (a 1 : ℤ) = 6 := by rw [a267689_a1]; norm_num
  have ha2 : (a 2 : ℤ) = 28 := by
    have := a267689_closed 1; norm_num at this; linarith
  have ha3 : (a 3 : ℤ) = 122 := by
    have := a267689_closed 2; norm_num at this; linarith
  have ha4 : (a 4 : ℤ) = 500 := by
    have := a267689_closed 3; norm_num at this; linarith
  refine ⟨fun n hn => ?_, ?_, fun n hn => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
    exact a267689_rec m
  · have hq : ∀ F : PowerSeries ℤ, F * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 - 4 * X)) =
        F - F * X ^ 1 * C (6 : ℤ) + F * X ^ 2 * C (7 : ℤ) + F * X ^ 3 * C (6 : ℤ) -
          F * X ^ 4 * C (8 : ℤ) := by
      intro F; simp only [map_ofNat]; ring
    have hr : ((1 + 2 * X) * (1 - 2 * X + 3 * X ^ 2 - 4 * X ^ 3) : PowerSeries ℤ) =
        1 - X ^ 2 + X ^ 3 * C (2 : ℤ) - X ^ 4 * C (8 : ℤ) := by
      simp only [map_ofNat]; ring
    rw [hq, hr]
    ext n
    simp only [map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X_pow]
    by_cases hn : n < 5
    · interval_cases n <;> simp [ha0, ha1, ha2, ha3, ha4]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
        show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, a267689_rec m]
      simp only [if_pos (show 1 ≤ m + 5 by omega), if_pos (show 2 ≤ m + 5 by omega),
        if_pos (show 3 ≤ m + 5 by omega), if_pos (show 4 ≤ m + 5 by omega),
        if_neg (show m + 5 ≠ 0 by omega), if_neg (show m + 5 ≠ 2 by omega),
        if_neg (show m + 5 ≠ 3 by omega), if_neg (show m + 5 ≠ 4 by omega)]
      ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [a267689_closed m]
    ring
