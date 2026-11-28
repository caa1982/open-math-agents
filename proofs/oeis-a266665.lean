import OMAStatements.S_oeis_a266665
import Mathlib

open OMA.S_oeis_a266665 PowerSeries

lemma a266665_step (t : ℕ) (i : ℤ) :
    state (t + 1) i = eca 47 (state t (i - 1)) (state t i) (state t (i + 1)) := rfl

lemma a266665_s1 (i : ℤ) : state 1 i = if i = 1 then false else true := by
  rw [a266665_step]
  simp only [state]
  by_cases h : -1 ≤ i ∧ i ≤ 1
  · obtain ⟨h1, h2⟩ := h
    interval_cases i <;> decide
  · rw [if_neg (show ¬ i = 1 by omega), decide_eq_false (show ¬ (i - 1 = 0) by omega),
      decide_eq_false (show ¬ (i = 0) by omega), decide_eq_false (show ¬ (i + 1 = 0) by omega)]
    decide

lemma a266665_per (m : ℕ) :
    (∀ i : ℤ, state (2 * m + 2) i =
      if i = 2 * (m : ℤ) + 1 ∨ i = 2 * (m : ℤ) + 2 then true else false) ∧
    (∀ i : ℤ, state (2 * m + 3) i =
      if i = 2 * (m : ℤ) + 2 ∨ i = 2 * (m : ℤ) + 3 then false else true) := by
  induction m with
  | zero =>
    have h2 : ∀ i : ℤ, state (2 * 0 + 2) i =
        if i = 2 * ((0 : ℕ) : ℤ) + 1 ∨ i = 2 * ((0 : ℕ) : ℤ) + 2 then true else false := by
      intro i
      rw [show 2 * 0 + 2 = 1 + 1 by rfl, a266665_step, a266665_s1, a266665_s1, a266665_s1]
      push_cast
      split_ifs <;> first | decide | omega
    refine ⟨h2, fun i => ?_⟩
    rw [show 2 * 0 + 3 = (2 * 0 + 2) + 1 by rfl, a266665_step, h2, h2, h2]
    push_cast
    split_ifs <;> first | decide | omega
  | succ m ih =>
    have h2 : ∀ i : ℤ, state (2 * (m + 1) + 2) i =
        if i = 2 * ((m + 1 : ℕ) : ℤ) + 1 ∨ i = 2 * ((m + 1 : ℕ) : ℤ) + 2 then true else false := by
      intro i
      rw [show 2 * (m + 1) + 2 = (2 * m + 3) + 1 by omega, a266665_step, ih.2, ih.2, ih.2]
      push_cast
      split_ifs <;> first | decide | omega
    refine ⟨h2, fun i => ?_⟩
    rw [show 2 * (m + 1) + 3 = (2 * (m + 1) + 2) + 1 by omega, a266665_step, h2, h2, h2]
    push_cast
    split_ifs <;> first | decide | omega

lemma a266665_ceven (m : ℕ) : cells (2 * m + 2) = 4 * m + 3 := by
  unfold cells
  have : (Finset.range (2 * (2 * m + 2) + 1)).filter
      (fun i : ℕ => !state (2 * m + 2) ((i : ℤ) - ((2 * m + 2 : ℕ) : ℤ))) =
      Finset.range (4 * m + 3) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, (a266665_per m).1]
    split_ifs with h <;> simp <;> push_cast at h ⊢ <;> omega
  rw [this, Finset.card_range]

lemma a266665_codd (m : ℕ) : cells (2 * m + 3) = 2 := by
  unfold cells
  have : (Finset.range (2 * (2 * m + 3) + 1)).filter
      (fun i : ℕ => !state (2 * m + 3) ((i : ℤ) - ((2 * m + 3 : ℕ) : ℤ))) =
      Finset.Icc (4 * m + 5) (4 * m + 6) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, (a266665_per m).2]
    split_ifs with h <;> simp <;> push_cast at h ⊢ <;> omega
  rw [this, Nat.card_Icc]
  omega

lemma a266665_c1 : cells 1 = 1 := by
  simp only [cells]; simp only [a266665_s1]; decide

lemma a266665_succ (n : ℕ) : a (n + 1) = a n + cells (n + 1) := by
  simp only [a, Finset.sum_range_succ (n := n + 1)]

lemma a266665_closed (m : ℕ) :
    2 * (a (m + 1) : ℤ) = ((m : ℤ) + 1) ^ 2 + 2 * ((m : ℤ) + 1) + (-1) ^ (m + 1) * (m : ℤ) - 1 := by
  induction m with
  | zero =>
    rw [a266665_succ]
    simp [a, a266665_c1]
    decide
  | succ m ih =>
    rw [a266665_succ]
    push_cast
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, a266665_ceven k]
      have e1 : ((-1 : ℤ)) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      have e2 : ((-1 : ℤ)) ^ (2 * k + 1 + 1) = 1 := by rw [pow_succ, pow_succ, pow_mul]; norm_num
      rw [e1] at ih
      rw [e2]
      push_cast at ih ⊢
      linarith
    · rw [show 2 * k + 1 + 1 + 1 = 2 * k + 3 by omega, a266665_codd k]
      have e1 : ((-1 : ℤ)) ^ (2 * k + 1 + 1) = 1 := by rw [pow_succ, pow_succ, pow_mul]; norm_num
      have e2 : ((-1 : ℤ)) ^ (2 * k + 1 + 1 + 1) = -1 := by
        rw [pow_succ, pow_succ, pow_succ, pow_mul]; norm_num
      rw [e1] at ih
      rw [e2]
      push_cast at ih ⊢
      linarith

lemma a266665_rec (m : ℕ) : (a (m + 6) : ℤ) = a (m + 5) + 2 * a (m + 4) - 2 * a (m + 3) -
    a (m + 2) + a (m + 1) := by
  have h0 := a266665_closed m
  have h1 := a266665_closed (m + 1)
  have h2 := a266665_closed (m + 2)
  have h3 := a266665_closed (m + 3)
  have h4 := a266665_closed (m + 4)
  have h5 := a266665_closed (m + 5)
  simp only [show m + 1 + 1 = m + 2 by omega, show m + 2 + 1 = m + 3 by omega,
    show m + 3 + 1 = m + 4 by omega, show m + 4 + 1 = m + 5 by omega,
    show m + 5 + 1 = m + 6 by omega, pow_succ] at h0 h1 h2 h3 h4 h5
  push_cast at h0 h1 h2 h3 h4 h5
  have : 2 * (a (m + 6) : ℤ) = 2 * (a (m + 5) + 2 * a (m + 4) - 2 * a (m + 3) -
      a (m + 2) + a (m + 1)) := by
    linear_combination h5 - h4 - 2 * h3 + 2 * h2 + h1 - h0
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a266665.main := by
  refine ⟨fun n hn => ?_, fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [a266665_closed m]
    push_cast
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    rw [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
      show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega,
      show m + 6 - 5 = m + 1 by omega]
    exact a266665_rec m
  · have hq : ∀ F : PowerSeries ℤ, F * ((1 - X) ^ 3 * (1 + X) ^ 2) =
        F - F * X ^ 1 - F * X ^ 2 * C (2 : ℤ) + F * X ^ 3 * C (2 : ℤ) + F * X ^ 4 - F * X ^ 5 := by
      intro F; simp only [map_ofNat]; ring
    have hr : (X * (1 + 3 * X + X ^ 3 - X ^ 4) : PowerSeries ℤ) =
        X ^ 1 + X ^ 2 * C (3 : ℤ) + X ^ 4 - X ^ 5 := by
      simp only [map_ofNat]; ring
    rw [hq, hr]
    ext n
    simp only [map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
    by_cases hn : n < 6
    · have h0 : a 0 = 0 := by decide
      have h1 := a266665_closed 0
      have h2 := a266665_closed 1
      have h3 := a266665_closed 2
      have h4 := a266665_closed 3
      have h5 := a266665_closed 4
      norm_num at h1 h2 h3 h4 h5
      have e1 : (a 1 : ℤ) = 1 := by linarith
      have e2 : (a 2 : ℤ) = 4 := by linarith
      have e3 : (a 3 : ℤ) = 6 := by linarith
      have e4 : (a 4 : ℤ) = 13 := by linarith
      have e5 : (a 5 : ℤ) = 15 := by linarith
      interval_cases n <;> simp [h0, e1, e2, e3, e4, e5]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      rw [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
        show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega,
        show m + 6 - 5 = m + 1 by omega, a266665_rec m]
      simp only [if_pos (show 1 ≤ m + 6 by omega), if_pos (show 2 ≤ m + 6 by omega),
        if_pos (show 3 ≤ m + 6 by omega), if_pos (show 4 ≤ m + 6 by omega),
        if_pos (show 5 ≤ m + 6 by omega),
        if_neg (show m + 6 ≠ 1 by omega), if_neg (show m + 6 ≠ 2 by omega),
        if_neg (show m + 6 ≠ 4 by omega), if_neg (show m + 6 ≠ 5 by omega)]
      ring
