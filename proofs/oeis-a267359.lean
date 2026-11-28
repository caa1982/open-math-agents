import OMAStatements.S_oeis_a267359
import Mathlib

open OMA.S_oeis_a267359 PowerSeries

lemma a267359_step (t : ℕ) (i : ℤ) :
    state (t + 1) i = eca 125 (state t (i - 1)) (state t i) (state t (i + 1)) := rfl

lemma a267359_s1 (i : ℤ) : state 1 i = if i = -1 then false else true := by
  rw [a267359_step]
  simp only [state]
  by_cases h : -1 ≤ i ∧ i ≤ 1
  · obtain ⟨h1, h2⟩ := h
    interval_cases i <;> decide
  · rw [if_neg (show ¬ i = -1 by omega), decide_eq_false (show ¬ (i - 1 = 0) by omega),
      decide_eq_false (show ¬ (i = 0) by omega), decide_eq_false (show ¬ (i + 1 = 0) by omega)]
    decide

lemma a267359_s2 (i : ℤ) : state 2 i = if -2 ≤ i ∧ i ≤ 0 then true else false := by
  rw [a267359_step, a267359_s1, a267359_s1, a267359_s1]
  split_ifs <;> first | decide | omega

lemma a267359_s3 (i : ℤ) : state 3 i = if i = -3 ∨ i = -1 then false else true := by
  rw [a267359_step, a267359_s2, a267359_s2, a267359_s2]
  split_ifs <;> first | decide | omega

lemma a267359_s4 (i : ℤ) : state 4 i = if -4 ≤ i ∧ i ≤ 0 then true else false := by
  rw [a267359_step, a267359_s3, a267359_s3, a267359_s3]
  split_ifs <;> first | decide | omega

def a267359_Po (j : ℤ) : Bool := if j = 0 ∨ j = 2 ∨ j = 3 ∨ j = 4 then false else true

def a267359_Pe (j : ℤ) : Bool := if (0 ≤ j ∧ j ≤ 4) ∨ j = 6 then true else false

def a267359_P (o : Bool) (j : ℤ) : Bool := if o then a267359_Po j else a267359_Pe j

lemma a267359_per (m : ℕ) :
    (∀ i : ℤ, state (2 * m + 5) i = a267359_Po (i + ((2 * m + 5 : ℕ) : ℤ))) ∧
    (∀ i : ℤ, state (2 * m + 6) i = a267359_Pe (i + ((2 * m + 6 : ℕ) : ℤ))) := by
  have chain : ∀ m : ℕ,
      (∀ i : ℤ, state (2 * m + 5) i = a267359_Po (i + ((2 * m + 5 : ℕ) : ℤ))) →
      (∀ i : ℤ, state (2 * m + 6) i = a267359_Pe (i + ((2 * m + 6 : ℕ) : ℤ))) := by
    intro m h i
    rw [show 2 * m + 6 = (2 * m + 5) + 1 by omega, a267359_step, h, h, h]
    simp only [a267359_Po, a267359_Pe]
    push_cast
    split_ifs <;> first | decide | omega
  induction m with
  | zero =>
    have h5 : ∀ i : ℤ, state (2 * 0 + 5) i = a267359_Po (i + ((2 * 0 + 5 : ℕ) : ℤ)) := by
      intro i
      rw [show 2 * 0 + 5 = 4 + 1 by rfl, a267359_step, a267359_s4, a267359_s4, a267359_s4]
      simp only [a267359_Po, a267359_Pe]
      push_cast
      split_ifs <;> first | decide | omega
    exact ⟨h5, chain 0 h5⟩
  | succ m ih =>
    have h5 : ∀ i : ℤ, state (2 * (m + 1) + 5) i =
        a267359_Po (i + ((2 * (m + 1) + 5 : ℕ) : ℤ)) := by
      intro i
      rw [show 2 * (m + 1) + 5 = (2 * m + 6) + 1 by omega, a267359_step, ih.2, ih.2, ih.2]
      simp only [a267359_Po, a267359_Pe]
      push_cast
      split_ifs <;> first | decide | omega
    exact ⟨h5, chain (m + 1) h5⟩

def a267359_T (n k : ℕ) : ℕ := if state n ((k : ℤ) - (n : ℤ)) then 10 ^ (2 * n - k) else 0

lemma a267359_a (n : ℕ) : a n = ∑ k ∈ Finset.range (2 * n + 1), a267359_T n k := rfl

lemma a267359_shift (o : Bool) (n : ℕ) (hn : ∀ i : ℤ, state n i = a267359_P o (i + (n : ℤ)))
    (hn2 : ∀ i : ℤ, state (n + 2) i = a267359_P o (i + ((n + 2 : ℕ) : ℤ))) (h5 : 5 ≤ n) :
    a (n + 2) = 10 ^ 4 * a n + (if o then 1111 else 0) := by
  rw [a267359_a, a267359_a, show 2 * (n + 2) + 1 = (2 * n + 1) + 1 + 1 + 1 + 1 by omega]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have hs : ∑ k ∈ Finset.range (2 * n + 1), a267359_T (n + 2) k =
      10 ^ 4 * ∑ k ∈ Finset.range (2 * n + 1), a267359_T n k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    unfold a267359_T
    rw [hn, hn2, sub_add_cancel, sub_add_cancel, show 2 * (n + 2) - k = (2 * n - k) + 4 by omega,
      pow_add]
    split_ifs <;> ring
  have hx : ∀ k, 2 * n + 1 ≤ k → a267359_T (n + 2) k =
      if o then 10 ^ (2 * (n + 2) - k) else 0 := by
    intro k hk
    unfold a267359_T
    rw [hn2, sub_add_cancel]
    clear hn hn2 hs
    cases o <;> simp only [a267359_P, a267359_Po, a267359_Pe] <;> split_ifs <;>
      first | rfl | (exfalso; push_cast at *; omega) | (simp at *)
  rw [hs, hx _ (by omega), hx _ (by omega), hx _ (by omega), hx _ (by omega),
    show 2 * (n + 2) - (2 * n + 1) = 3 by omega, show 2 * (n + 2) - (2 * n + 1 + 1) = 2 by omega,
    show 2 * (n + 2) - (2 * n + 1 + 1 + 1) = 1 by omega,
    show 2 * (n + 2) - (2 * n + 1 + 1 + 1 + 1) = 0 by omega]
  cases o <;> simp

lemma a267359_odd (m : ℕ) : a (2 * m + 7) = 10 ^ 4 * a (2 * m + 5) + 1111 := by
  have := a267359_shift true (2 * m + 5) (a267359_per m).1
    (by rw [show 2 * m + 5 + 2 = 2 * (m + 1) + 5 by omega]; exact (a267359_per (m + 1)).1) (by omega)
  simpa using this

lemma a267359_even (m : ℕ) : a (2 * m + 8) = 10 ^ 4 * a (2 * m + 6) := by
  have := a267359_shift false (2 * m + 6) (a267359_per m).2
    (by rw [show 2 * m + 6 + 2 = 2 * (m + 1) + 6 by omega]; exact (a267359_per (m + 1)).2) (by omega)
  simpa using this

lemma a267359_rec (n : ℕ) (h : 9 ≤ n) :
    (a n : ℤ) = 10001 * a (n - 2) - 10000 * a (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have h1 := a267359_odd (k + 1)
    have h2 := a267359_odd k
    rw [show 2 * (k + 1) + 7 = 2 * k + 9 by omega, show 2 * (k + 1) + 5 = 2 * k + 7 by omega] at h1
    rw [show 2 * k + 9 - 2 = 2 * k + 7 by omega, show 2 * k + 9 - 4 = 2 * k + 5 by omega]
    have := congrArg (fun x : ℕ => (x : ℤ)) h1
    have := congrArg (fun x : ℕ => (x : ℤ)) h2
    push_cast at *
    linarith
  · have h1 := a267359_even (k + 1)
    have h2 := a267359_even k
    rw [show 2 * (k + 1) + 8 = 2 * k + 1 + 9 by omega, show 2 * (k + 1) + 6 = 2 * k + 8 by omega] at h1
    rw [show 2 * k + 1 + 9 - 2 = 2 * k + 8 by omega, show 2 * k + 1 + 9 - 4 = 2 * k + 6 by omega]
    have := congrArg (fun x : ℕ => (x : ℤ)) h1
    have := congrArg (fun x : ℕ => (x : ℤ)) h2
    push_cast at *
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a267359.main := by
  have ha0 : a 0 = 1 := by simp [a267359_a, a267359_T, state]
  have ha1 : a 1 = 11 := by
    simp only [a267359_a, Finset.sum_range_succ, Finset.sum_range_zero, a267359_T, a267359_s1]
    norm_num
  have ha2 : a 2 = 11100 := by
    simp only [a267359_a, Finset.sum_range_succ, Finset.sum_range_zero, a267359_T, a267359_s2]
    norm_num
  have ha3 : a 3 = 101111 := by
    simp only [a267359_a, Finset.sum_range_succ, Finset.sum_range_zero, a267359_T, a267359_s3]
    norm_num
  have ha4 : a 4 = 111110000 := by
    simp only [a267359_a, Finset.sum_range_succ, Finset.sum_range_zero, a267359_T, a267359_s4]
    norm_num
  have ha5 : a 5 = 1000111111 := by
    simp only [a267359_a, Finset.sum_range_succ, Finset.sum_range_zero, a267359_T,
      (a267359_per 0).1, a267359_Po]
    norm_num
  have ha6 : a 6 = 1111101000000 := by
    simp only [a267359_a, Finset.sum_range_succ, Finset.sum_range_zero, a267359_T,
      (a267359_per 0).2, a267359_Pe]
    norm_num
  have ha7 : a 7 = 10001111111111 := by rw [a267359_odd 0, ha5]; norm_num
  have ha8 : a 8 = 11111010000000000 := by rw [a267359_even 0, ha6]; norm_num
  refine ⟨fun n hn => a267359_rec n (by omega), ?_⟩
  have hq : ∀ F : PowerSeries ℤ, F * ((1 - X) * (1 + X) * (1 - 100 * X) * (1 + 100 * X)) =
      F - F * X ^ 2 * C (10001 : ℤ) + F * X ^ 4 * C (10000 : ℤ) := by
    intro F; simp only [map_ofNat]; ring
  have hr : (1 + 11 * X + 1099 * X ^ 2 - 8900 * X ^ 3 + 108900 * X ^ 4 - 10990000 * X ^ 5 +
      890000 * X ^ 6 + 11000000 * X ^ 7 - 1000000 * X ^ 8 : PowerSeries ℤ) =
      1 + X ^ 1 * C (11 : ℤ) + X ^ 2 * C (1099 : ℤ) - X ^ 3 * C (8900 : ℤ) +
      X ^ 4 * C (108900 : ℤ) - X ^ 5 * C (10990000 : ℤ) + X ^ 6 * C (890000 : ℤ) +
      X ^ 7 * C (11000000 : ℤ) - X ^ 8 * C (1000000 : ℤ) := by
    simp only [map_ofNat]; ring
  rw [hq, hr]
  ext n
  simp only [map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X_pow]
  by_cases hn : n < 9
  · interval_cases n <;> simp [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8]
  · rw [a267359_rec n (by omega)]
    simp only [if_pos (show 2 ≤ n by omega), if_pos (show 4 ≤ n by omega),
      if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 2 by omega),
      if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 5 by omega),
      if_neg (show n ≠ 6 by omega), if_neg (show n ≠ 7 by omega), if_neg (show n ≠ 8 by omega)]
    ring
