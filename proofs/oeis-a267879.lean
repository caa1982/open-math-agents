import OMAStatements.S_oeis_a267879
import Mathlib

open OMA.S_oeis_a267879 PowerSeries

lemma a267879_step (t : ℕ) (i : ℤ) :
    state (t + 1) i = eca 233 (state t (i - 1)) (state t i) (state t (i + 1)) := rfl

lemma a267879_s1 (i : ℤ) : state 1 i = if -1 ≤ i ∧ i ≤ 1 then false else true := by
  rw [a267879_step]
  simp only [state]
  by_cases h : -1 ≤ i ∧ i ≤ 1
  · obtain ⟨h1, h2⟩ := h
    interval_cases i <;> decide
  · rw [if_neg h, decide_eq_false (show ¬ (i - 1 = 0) by omega), decide_eq_false (show ¬ (i = 0) by omega),
      decide_eq_false (show ¬ (i + 1 = 0) by omega)]
    decide

lemma a267879_s2 (i : ℤ) : state 2 i = if i = -1 ∨ i = 1 then false else true := by
  rw [a267879_step, a267879_s1, a267879_s1, a267879_s1]
  split_ifs <;> first | decide | omega

lemma a267879_s3 (i : ℤ) : state 3 i = if i = 0 then false else true := by
  rw [a267879_step, a267879_s2, a267879_s2, a267879_s2]
  split_ifs <;> first | decide | omega

lemma a267879_s4 (i : ℤ) : state 4 i = true := by
  rw [a267879_step, a267879_s3, a267879_s3, a267879_s3]
  split_ifs <;> first | decide | omega

lemma a267879_big (t : ℕ) : ∀ i, state (t + 4) i = true := by
  induction t with
  | zero => exact a267879_s4
  | succ t ih =>
    intro i
    rw [show t + 1 + 4 = (t + 4) + 1 by omega, a267879_step, ih, ih, ih]
    decide

lemma a267879_m0 : mid 0 = 1 := by simp [mid, state]
lemma a267879_m1 : mid 1 = 0 := by simp [mid, a267879_s1]
lemma a267879_m2 : mid 2 = 1 := by simp [mid, a267879_s2]
lemma a267879_m3 : mid 3 = 0 := by simp [mid, a267879_s3]
lemma a267879_mbig (t : ℕ) : mid (t + 4) = 1 := by simp [mid, a267879_big]

lemma a267879_succ (n : ℕ) : a (n + 1) = 10 * a n + mid (n + 1) := by
  unfold a
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]
  ring

lemma a267879_a0 : a 0 = 1 := by simp [a, a267879_m0]
lemma a267879_a1 : a 1 = 10 := by rw [a267879_succ, a267879_a0, a267879_m1]
lemma a267879_a2 : a 2 = 101 := by rw [a267879_succ, a267879_a1, a267879_m2]
lemma a267879_a3 : a 3 = 1010 := by rw [a267879_succ, a267879_a2, a267879_m3]

lemma a267879_closed (m : ℕ) : 9 * (a (m + 3) : ℤ) = 9091 * 10 ^ m - 1 := by
  induction m with
  | zero => rw [a267879_a3]; norm_num
  | succ m ih =>
    rw [show m + 1 + 3 = (m + 3) + 1 by omega, a267879_succ,
      show m + 3 + 1 = m + 4 by omega, a267879_mbig, pow_succ]
    push_cast
    linarith

lemma a267879_rec (m : ℕ) : (a (m + 5) : ℤ) = 11 * a (m + 4) - 10 * a (m + 3) := by
  have h1 := a267879_closed m
  have h2 := a267879_closed (m + 1)
  have h3 := a267879_closed (m + 2)
  rw [show m + 1 + 3 = m + 4 by omega] at h2
  rw [show m + 2 + 3 = m + 5 by omega] at h3
  rw [pow_succ] at h2
  rw [pow_succ, pow_succ] at h3
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a267879.main := by
  have ha4 : a 4 = 10101 := by
    rw [a267879_succ, a267879_a3, show (3 + 1 : ℕ) = 0 + 4 by rfl, a267879_mbig]
  refine ⟨fun n hn => ?_, ?_, fun n hn => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]
    exact a267879_rec m
  · have hq : ∀ F : PowerSeries ℤ, F * ((1 - X) * (1 - 10 * X)) =
        F - F * X ^ 1 * C (11 : ℤ) + F * X ^ 2 * C (10 : ℤ) := by
      intro F; simp only [map_ofNat]; ring
    have hr : (1 - X + X ^ 2 - X ^ 3 + X ^ 4 : PowerSeries ℤ) =
        1 - X ^ 1 + X ^ 2 - X ^ 3 + X ^ 4 := by ring
    rw [hq, hr]
    ext n
    simp only [map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X_pow]
    by_cases hn : n < 5
    · interval_cases n <;> simp [a267879_a0, a267879_a1, a267879_a2, a267879_a3, ha4]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, a267879_rec m]
      simp only [if_pos (show 1 ≤ m + 5 by omega), if_pos (show 2 ≤ m + 5 by omega),
        if_neg (show m + 5 ≠ 0 by omega), if_neg (show m + 5 ≠ 1 by omega),
        if_neg (show m + 5 ≠ 2 by omega), if_neg (show m + 5 ≠ 3 by omega),
        if_neg (show m + 5 ≠ 4 by omega)]
      ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [show m + 3 - 3 = m by omega]
    exact a267879_closed m
