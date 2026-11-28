import OMAStatements.S_oeis_a266680
import Mathlib

open OMA.S_oeis_a266680 PowerSeries

lemma a266680_step (t : ℕ) (i : ℤ) :
    state (t + 1) i = eca 175 (state t (i - 1)) (state t i) (state t (i + 1)) := rfl

lemma a266680_s1 (i : ℤ) : state 1 i = if i = 1 then false else true := by
  rw [a266680_step]
  simp only [state]
  by_cases h : -1 ≤ i ∧ i ≤ 1
  · obtain ⟨h1, h2⟩ := h
    interval_cases i <;> decide
  · rw [if_neg (show ¬ i = 1 by omega), decide_eq_false (show ¬ (i - 1 = 0) by omega),
      decide_eq_false (show ¬ (i = 0) by omega), decide_eq_false (show ¬ (i + 1 = 0) by omega)]
    decide

lemma a266680_s (t : ℕ) : ∀ i : ℤ, state (t + 1) i = if i = 1 - (t : ℤ) then false else true := by
  induction t with
  | zero => intro i; simpa using a266680_s1 i
  | succ t ih =>
    intro i
    rw [a266680_step, ih, ih, ih]
    push_cast
    split_ifs <;> first | decide | omega

lemma a266680_m0 : mid 0 = 1 := by simp [mid, state]
lemma a266680_m1 : mid 1 = 1 := by simp [mid, a266680_s1]
lemma a266680_m2 : mid 2 = 0 := by simp [mid, a266680_s 1]
lemma a266680_mbig (t : ℕ) : mid (t + 3) = 1 := by
  have h : ¬ ((0 : ℤ) = 1 - ((t + 2 : ℕ) : ℤ)) := by push_cast; omega
  unfold mid
  rw [show t + 3 = (t + 2) + 1 by omega, a266680_s (t + 2), if_neg h]
  rfl

lemma a266680_succ (n : ℕ) : a (n + 1) = 10 * a n + mid (n + 1) := by
  unfold a
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]
  ring

lemma a266680_a0 : a 0 = 1 := by simp [a, a266680_m0]
lemma a266680_a1 : a 1 = 11 := by rw [a266680_succ, a266680_a0, a266680_m1]
lemma a266680_a2 : a 2 = 110 := by rw [a266680_succ, a266680_a1, a266680_m2]
lemma a266680_a3 : a 3 = 1101 := by
  rw [a266680_succ, a266680_a2, show (2 + 1 : ℕ) = 0 + 3 by rfl, a266680_mbig]

lemma a266680_rec (m : ℕ) : (a (m + 4) : ℤ) = 11 * a (m + 3) - 10 * a (m + 2) := by
  have h1 := a266680_succ (m + 3)
  have h2 := a266680_succ (m + 2)
  rw [show m + 3 + 1 = (m + 1) + 3 by omega, a266680_mbig] at h1
  rw [show m + 2 + 1 = m + 3 by omega] at h1 h2
  rw [show m + 1 + 3 = m + 4 by omega] at h1
  rcases m with _ | m
  · rw [show (0 + 3 : ℕ) = 0 + 3 by rfl, a266680_mbig] at h2
    have := congrArg (fun x : ℕ => (x : ℤ)) h1
    have := congrArg (fun x : ℕ => (x : ℤ)) h2
    push_cast at *
    linarith
  · rw [show m + 1 + 3 = m + 4 by omega] at h2
    rw [show m + 4 = (m + 1) + 3 by omega, a266680_mbig] at h2
    have := congrArg (fun x : ℕ => (x : ℤ)) h1
    have := congrArg (fun x : ℕ => (x : ℤ)) h2
    push_cast at *
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a266680.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
    exact a266680_rec m
  · have hq : ∀ F : PowerSeries ℤ, F * ((1 - X) * (1 - 10 * X)) =
        F - F * X ^ 1 * C (11 : ℤ) + F * X ^ 2 * C (10 : ℤ) := by
      intro F; simp only [map_ofNat]; ring
    have hr : (1 - X ^ 2 + X ^ 3 : PowerSeries ℤ) = 1 - X ^ 2 + X ^ 3 := rfl
    rw [hq, hr]
    ext n
    simp only [map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X_pow]
    by_cases hn : n < 4
    · interval_cases n <;> simp [a266680_a0, a266680_a1, a266680_a2, a266680_a3]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, a266680_rec m]
      simp only [if_pos (show 1 ≤ m + 4 by omega), if_pos (show 2 ≤ m + 4 by omega),
        if_neg (show m + 4 ≠ 0 by omega), if_neg (show m + 4 ≠ 2 by omega),
        if_neg (show m + 4 ≠ 3 by omega)]
      ring
