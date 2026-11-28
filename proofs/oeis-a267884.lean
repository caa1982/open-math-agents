import OMAStatements.S_oeis_a267884
import Mathlib

open OMA.S_oeis_a267884 PowerSeries

lemma a267884_step (t : ℕ) (i : ℤ) :
    state (t + 1) i = eca 233 (state t (i - 1)) (state t i) (state t (i + 1)) := rfl

lemma a267884_s1 (i : ℤ) : state 1 i = if -1 ≤ i ∧ i ≤ 1 then false else true := by
  rw [a267884_step]
  simp only [state]
  by_cases h : -1 ≤ i ∧ i ≤ 1
  · obtain ⟨h1, h2⟩ := h
    interval_cases i <;> decide
  · rw [if_neg h, decide_eq_false (show ¬ (i - 1 = 0) by omega), decide_eq_false (show ¬ (i = 0) by omega),
      decide_eq_false (show ¬ (i + 1 = 0) by omega)]
    decide

lemma a267884_s2 (i : ℤ) : state 2 i = if i = -1 ∨ i = 1 then false else true := by
  rw [a267884_step, a267884_s1, a267884_s1, a267884_s1]
  split_ifs <;> first | decide | omega

lemma a267884_s3 (i : ℤ) : state 3 i = if i = 0 then false else true := by
  rw [a267884_step, a267884_s2, a267884_s2, a267884_s2]
  split_ifs <;> first | decide | omega

lemma a267884_s4 (i : ℤ) : state 4 i = true := by
  rw [a267884_step, a267884_s3, a267884_s3, a267884_s3]
  split_ifs <;> first | decide | omega

lemma a267884_big (t : ℕ) : ∀ i, state (t + 4) i = true := by
  induction t with
  | zero => exact a267884_s4
  | succ t ih =>
    intro i
    rw [show t + 1 + 4 = (t + 4) + 1 by omega, a267884_step, ih, ih, ih]
    decide

lemma a267884_c0 : cells 0 = 0 := by decide
lemma a267884_c1 : cells 1 = 3 := by
  unfold cells; simp only [a267884_s1]; decide
lemma a267884_c2 : cells 2 = 2 := by
  unfold cells; simp only [a267884_s2]; decide
lemma a267884_c3 : cells 3 = 1 := by
  unfold cells; simp only [a267884_s3]; decide
lemma a267884_cbig (t : ℕ) : cells (t + 4) = 0 := by
  unfold cells; simp only [a267884_big]; simp

lemma a267884_a3 (m : ℕ) : a (m + 3) = 6 := by
  induction m with
  | zero =>
    simp only [a, Finset.sum_range_succ, Finset.sum_range_zero, a267884_c0, a267884_c1,
      a267884_c2, a267884_c3]
  | succ m ih =>
    have : a (m + 1 + 3) = a (m + 3) + cells (m + 4) := by
      simp only [a, show m + 1 + 3 + 1 = (m + 3 + 1) + 1 by omega, Finset.sum_range_succ (n := m + 3 + 1)]
    rw [this, ih, a267884_cbig]

theorem OMA.solution : type_of% @OMA.S_oeis_a267884.main := by
  have ha0 : a 0 = 0 := by simp [a, a267884_c0]
  have ha1 : a 1 = 3 := by simp [a, Finset.sum_range_succ, a267884_c0, a267884_c1]
  have ha2 : a 2 = 5 := by simp [a, Finset.sum_range_succ, a267884_c0, a267884_c1, a267884_c2]
  refine ⟨fun n hn => ?_, fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact a267884_a3 m
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [show m + 4 - 1 = m + 3 by omega, show m + 4 = (m + 1) + 3 by omega, a267884_a3, a267884_a3]
  · have hq : ∀ F : PowerSeries ℤ, F * (1 - X) = F - F * X ^ 1 := by intro F; ring
    have hr : (X * (3 + 2 * X + X ^ 2) : PowerSeries ℤ) = X ^ 1 * C (3 : ℤ) + X ^ 2 * C (2 : ℤ) + X ^ 3 := by
      simp only [map_ofNat, pow_one]; ring
    rw [hq, hr]
    ext n
    simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_mul_C, coeff_X_pow]
    by_cases hn : n < 4
    · interval_cases n <;> simp [ha0, ha1, ha2, a267884_a3 0]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      rw [show m + 4 - 1 = m + 3 by omega, show m + 4 = (m + 1) + 3 by omega, a267884_a3, a267884_a3]
      simp
