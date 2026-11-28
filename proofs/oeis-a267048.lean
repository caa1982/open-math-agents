import OMAStatements.S_oeis_a267048
import Mathlib

open OMA.S_oeis_a267048 PowerSeries

lemma a267048_step (t : ℕ) (i : ℤ) :
    state (t + 1) i = eca 91 (state t (i - 1)) (state t i) (state t (i + 1)) := rfl

lemma a267048_s1 (i : ℤ) : state 1 i = if i = 0 then false else true := by
  rw [a267048_step]
  simp only [state]
  by_cases h : -1 ≤ i ∧ i ≤ 1
  · obtain ⟨h1, h2⟩ := h
    interval_cases i <;> decide
  · rw [if_neg (show ¬ i = 0 by omega), decide_eq_false (show ¬ (i - 1 = 0) by omega),
      decide_eq_false (show ¬ (i = 0) by omega), decide_eq_false (show ¬ (i + 1 = 0) by omega)]
    decide

lemma a267048_s2 (i : ℤ) : state 2 i = if i = -1 ∨ i = 1 then true else false := by
  rw [a267048_step, a267048_s1, a267048_s1, a267048_s1]
  split_ifs <;> first | decide | omega

lemma a267048_s3 (i : ℤ) : state 3 i = if -1 ≤ i ∧ i ≤ 1 then false else true := by
  rw [a267048_step, a267048_s2, a267048_s2, a267048_s2]
  split_ifs <;> first | decide | omega

lemma a267048_per (m : ℕ) : (∀ i : ℤ, state (2 * m + 3) i = if -1 ≤ i ∧ i ≤ 1 then false else true) ∧
    (∀ i : ℤ, state (2 * m + 4) i = if -2 ≤ i ∧ i ≤ 2 then true else false) := by
  induction m with
  | zero =>
    refine ⟨a267048_s3, fun i => ?_⟩
    rw [show 2 * 0 + 4 = 3 + 1 by rfl, a267048_step, a267048_s3, a267048_s3, a267048_s3]
    split_ifs <;> first | decide | omega
  | succ m ih =>
    have h1 : ∀ i : ℤ, state (2 * (m + 1) + 3) i = if -1 ≤ i ∧ i ≤ 1 then false else true := by
      intro i
      rw [show 2 * (m + 1) + 3 = (2 * m + 4) + 1 by omega, a267048_step, ih.2, ih.2, ih.2]
      split_ifs <;> first | decide | omega
    refine ⟨h1, fun i => ?_⟩
    rw [show 2 * (m + 1) + 4 = (2 * (m + 1) + 3) + 1 by omega, a267048_step, h1, h1, h1]
    split_ifs <;> first | decide | omega

lemma a267048_codd (m : ℕ) : cells (2 * m + 3) = 3 := by
  unfold cells
  have : (Finset.range (2 * (2 * m + 3) + 1)).filter
      (fun i : ℕ => !state (2 * m + 3) ((i : ℤ) - ((2 * m + 3 : ℕ) : ℤ))) =
      Finset.Icc (2 * m + 2) (2 * m + 4) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, (a267048_per m).1]
    split_ifs with h <;> simp <;> push_cast at h ⊢ <;> omega
  rw [this, Nat.card_Icc]
  omega

lemma a267048_ceven (m : ℕ) : cells (2 * m + 4) = 4 * m + 4 := by
  unfold cells
  have : (Finset.range (2 * (2 * m + 4) + 1)).filter
      (fun i : ℕ => !state (2 * m + 4) ((i : ℤ) - ((2 * m + 4 : ℕ) : ℤ))) =
      Finset.range (2 * m + 2) ∪ Finset.Ico (2 * m + 7) (4 * m + 9) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico,
      (a267048_per m).2]
    split_ifs with h <;> simp <;> push_cast at h ⊢ <;> omega
  rw [this, Finset.card_union_of_disjoint]
  · simp only [Finset.card_range, Nat.card_Ico]
    omega
  · rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega

lemma a267048_closed (n : ℕ) (h : 3 ≤ n) : (a n : ℤ) = if n % 2 = 1 then 3 else 2 * (n : ℤ) - 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [if_pos (by omega)]
    simp only [a, a267048_codd k]
    norm_num
  · rw [if_neg (by omega), show 2 * k + 1 + 3 = 2 * (k + 0) + 4 by omega]
    simp only [a, add_zero, a267048_ceven k]
    push_cast
    ring

lemma a267048_a0 : a 0 = 0 := by decide
lemma a267048_a1 : a 1 = 1 := by
  simp only [a, cells]; simp only [a267048_s1]; decide
lemma a267048_a2 : a 2 = 3 := by
  simp only [a, cells]; simp only [a267048_s2]; decide

lemma a267048_rec (n : ℕ) (h : 7 ≤ n) : (a n : ℤ) = 2 * a (n - 2) - a (n - 4) := by
  rw [a267048_closed n (by omega), a267048_closed (n - 2) (by omega),
    a267048_closed (n - 4) (by omega)]
  have e1 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have e2 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
  rw [e1, e2]
  split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a267048.main := by
  refine ⟨fun n hn => ?_, fun n hn => a267048_rec n (by omega), ?_⟩
  · rw [a267048_closed n (by omega)]
    rcases Nat.even_or_odd n with he | ho
    · rw [he.neg_one_pow, if_neg (by rcases he with ⟨k, hk⟩; omega)]
      ring
    · rw [ho.neg_one_pow, if_pos (by rcases ho with ⟨k, hk⟩; omega)]
      ring
  · have hq : ∀ F : PowerSeries ℤ, F * ((1 - X) ^ 2 * (1 + X) ^ 2) =
        F - F * X ^ 2 * C (2 : ℤ) + F * X ^ 4 := by
      intro F; simp only [map_ofNat]; ring
    have hr : (X * (1 + 3 * X + X ^ 2 - 2 * X ^ 3 - 2 * X ^ 4 + 3 * X ^ 5) : PowerSeries ℤ) =
        X ^ 1 + X ^ 2 * C (3 : ℤ) + X ^ 3 - X ^ 4 * C (2 : ℤ) - X ^ 5 * C (2 : ℤ) + X ^ 6 * C (3 : ℤ) := by
      simp only [map_ofNat]; ring
    rw [hq, hr]
    ext n
    simp only [map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
    by_cases hn : n < 7
    · have h3 := a267048_closed 3 (by norm_num)
      have h4 := a267048_closed 4 (by norm_num)
      have h5 := a267048_closed 5 (by norm_num)
      have h6 := a267048_closed 6 (by norm_num)
      norm_num at h3 h4 h5 h6
      interval_cases n <;> simp [a267048_a0, a267048_a1, a267048_a2, h3, h4, h5, h6]
    · rw [a267048_rec n (by omega)]
      simp only [if_pos (show 2 ≤ n by omega), if_pos (show 4 ≤ n by omega),
        if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega),
        if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 5 by omega), if_neg (show n ≠ 6 by omega)]
      ring
