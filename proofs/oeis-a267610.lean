import OMAStatements.S_oeis_a267610
import Mathlib

open OMA.S_oeis_a267610 PowerSeries

def a267610_q : ℕ → ℤ → Bool
  | 0, i => decide (i = 0)
  | t + 1, i => (a267610_q t (i - 1) != a267610_q t (i + 1))

lemma a267610_qpar (t : ℕ) : ∀ i : ℤ, (i + t) % 2 = 1 → a267610_q t i = false := by
  induction t with
  | zero =>
    intro i hi
    simp only [a267610_q, decide_eq_false_iff_not]
    omega
  | succ t ih =>
    intro i hi
    simp only [a267610_q]
    rw [ih (i - 1) (by push_cast at hi; omega), ih (i + 1) (by push_cast at hi; omega)]
    rfl

lemma a267610_qout (t : ℕ) : ∀ i : ℤ, i < -(t : ℤ) → a267610_q t i = false := by
  induction t with
  | zero =>
    intro i hi
    simp only [a267610_q, decide_eq_false_iff_not]
    omega
  | succ t ih =>
    intro i hi
    simp only [a267610_q]
    rw [ih (i - 1) (by push_cast at hi; omega), ih (i + 1) (by push_cast at hi; omega)]
    rfl

lemma a267610_qbin (t : ℕ) : ∀ j : ℕ, a267610_q t (2 * (j : ℤ) - t) = decide (Odd (t.choose j)) := by
  induction t with
  | zero =>
    intro j
    rcases j with _ | j
    · simp [a267610_q]
    · simp only [a267610_q, Nat.choose_zero_succ]
      rw [decide_eq_false (by push_cast; omega)]
      simp
  | succ t ih =>
    intro j
    rcases j with _ | j
    · simp only [a267610_q]
      rw [a267610_qout t _ (by push_cast; omega),
        show (2 * ((0 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) + 1) = 2 * ((0 : ℕ) : ℤ) - t by push_cast; ring,
        ih 0]
      simp
    · simp only [a267610_q]
      rw [show (2 * ((j + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) - 1) = 2 * (j : ℤ) - t by push_cast; ring,
        show (2 * ((j + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) + 1) = 2 * ((j + 1 : ℕ) : ℤ) - t by
          push_cast; ring, ih j, ih (j + 1), Nat.choose_succ_succ]
      have key : Odd (t.choose j + t.choose (j + 1)) ↔ (Odd (t.choose j) ↔ ¬ Odd (t.choose (j + 1))) := by
        rw [Nat.odd_add, ← Nat.not_odd_iff_even]
      rw [show decide (Odd (t.choose j + t.choose (j + 1))) =
        decide (Odd (t.choose j) ↔ ¬ Odd (t.choose (j + 1))) from decide_eq_decide.mpr key]
      by_cases h1 : Odd (t.choose j) <;> by_cases h2 : Odd (t.choose (j + 1)) <;> simp [h1, h2]

lemma a267610_cell (k : ℕ) : ∀ i : ℤ,
    cell 182 k i = (decide (-(k : ℤ) ≤ i ∧ i ≤ k) && !a267610_q (k + 1) i) := by
  induction k with
  | zero =>
    intro i
    by_cases h : i = 0
    · subst h; decide
    · simp only [cell, decide_eq_false h, Nat.cast_zero, neg_zero]
      rw [decide_eq_false (by omega)]
      rfl
  | succ k ih =>
    intro i
    have e1 : a267610_q (k + 1) ((k : ℤ) + 1) = true := by
      have := a267610_qbin (k + 1) (k + 1)
      rw [Nat.choose_self] at this
      rw [show ((k : ℤ) + 1) = 2 * ((k + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) by push_cast; ring, this]
      decide
    have e2 : a267610_q (k + 1) (-((k : ℤ) + 1)) = true := by
      have := a267610_qbin (k + 1) 0
      rw [Nat.choose_zero_right] at this
      rw [show -((k : ℤ) + 1) = 2 * ((0 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) by push_cast; ring, this]
      decide
    have hA : i = -(k : ℤ) → a267610_q (k + 1) (i - 1) = true := by
      intro h; rw [show i - 1 = -((k : ℤ) + 1) by omega]; exact e2
    have hC : i = (k : ℤ) → a267610_q (k + 1) (i + 1) = true := by
      intro h; rw [show i + 1 = (k : ℤ) + 1 by omega]; exact e1
    have pa : (i + (k + 1)) % 2 = 0 → a267610_q (k + 1) (i - 1) = false ∧
        a267610_q (k + 1) (i + 1) = false := by
      intro h
      exact ⟨a267610_qpar _ _ (by push_cast; omega), a267610_qpar _ _ (by push_cast; omega)⟩
    have pb : (i + (k + 1)) % 2 = 1 → a267610_q (k + 1) i = false := by
      intro h; exact a267610_qpar _ _ (by push_cast; omega)
    have hstep : cell 182 (k + 1) i =
        ruleOut 182 (cell 182 k (i - 1)) (cell 182 k i) (cell 182 k (i + 1)) := rfl
    have hq : a267610_q (k + 1 + 1) i = (a267610_q (k + 1) (i - 1) != a267610_q (k + 1) (i + 1)) := rfl
    rw [hstep, ih, ih, ih, hq]
    push_cast
    generalize a267610_q (k + 1) (i - 1) = a at *
    generalize a267610_q (k + 1) i = b at *
    generalize a267610_q (k + 1) (i + 1) = c at *
    rcases (show i ≤ -(k : ℤ) - 2 ∨ i = -(k : ℤ) - 1 ∨ i = -(k : ℤ) ∨ (-(k : ℤ) < i ∧ i < k) ∨
      i = k ∨ i = (k : ℤ) + 1 ∨ (k : ℤ) + 2 ≤ i by omega) with h | h | h | h | h | h | h <;>
    cases a <;> cases b <;> cases c <;>
    simp only [Bool.true_eq_false, Bool.false_eq_true, and_false, and_true,
      imp_false, imp_true_iff] at hA hC pa pb <;>
    simp (disch := omega) only [decide_eq_true, decide_eq_false, Bool.not_true, Bool.not_false,
      Bool.and_false, Bool.and_true] <;>
    first | rfl | decide | (exfalso; omega)

lemma a267610_pairs (f : ℕ → ℕ) (m : ℕ) : ∑ j ∈ Finset.range (2 * m + 1), f j =
    f 0 + ∑ j ∈ Finset.range m, (f (2 * j + 1) + f (2 * j + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega]
    ring

def a267610_odd (m : ℕ) : ℕ := ((Finset.range (m + 1)).filter (fun j => Odd (m.choose j))).card

lemma a267610_on (k : ℕ) : onCount 182 k +
    ∑ j ∈ Finset.range (2 * k + 1), (if a267610_q (k + 1) ((j : ℤ) - k) then 1 else 0) = 2 * k + 1 := by
  unfold onCount
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl ?_).trans (by simp : ∑ j ∈ Finset.range (2 * k + 1), (1 : ℕ) = 2 * k + 1)
  intro j hj
  rw [Finset.mem_range] at hj
  rw [a267610_cell, decide_eq_true (by omega)]
  cases a267610_q (k + 1) ((j : ℤ) - k) <;> rfl

lemma a267610_qsum (k : ℕ) :
    ∑ j ∈ Finset.range (2 * k + 1), (if a267610_q (k + 1) ((j : ℤ) - k) then 1 else 0) =
    ∑ j ∈ Finset.range k, (if Odd ((k + 1).choose (j + 1)) then 1 else 0) := by
  rw [a267610_pairs]
  rw [a267610_qpar (k + 1) _ (by push_cast; omega)]
  simp only [if_false, Bool.false_eq_true, zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  rw [a267610_qpar (k + 1) (((2 * j + 2 : ℕ) : ℤ) - k) (by push_cast; omega)]
  rw [show ((2 * j + 1 : ℕ) : ℤ) - k = 2 * ((j + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) by push_cast; ring,
    a267610_qbin]
  simp

lemma a267610_oddeq (k : ℕ) : a267610_odd (k + 1) =
    ∑ j ∈ Finset.range k, (if Odd ((k + 1).choose (j + 1)) then 1 else 0) + 2 := by
  unfold a267610_odd
  rw [Finset.card_filter, Finset.sum_range_succ', show k + 1 = k + 1 by rfl, Finset.sum_range_succ]
  simp only [Nat.choose_zero_right, Nat.choose_self, odd_one, if_true]

lemma a267610_off (k : ℕ) : ((2 * k + 1 : ℤ) - onCount 182 k) = (a267610_odd (k + 1) : ℤ) - 2 := by
  have h1 := a267610_on k
  rw [a267610_qsum] at h1
  have h2 := a267610_oddeq k
  have := congrArg (fun x : ℕ => (x : ℤ)) h1
  have := congrArg (fun x : ℕ => (x : ℤ)) h2
  push_cast at *
  linarith

lemma a267610_A (n : ℕ) : A006046 (n + 1) = A006046 n + a267610_odd n := by
  simp only [A006046, Finset.sum_range_succ, a267610_odd]

lemma a267610_closed (n : ℕ) : a n = (A006046 (n + 2) : ℤ) - (2 * n + 3) := by
  induction n with
  | zero =>
    have h0 : a 0 = (2 * ((0 : ℕ) : ℤ) + 1 - onCount 182 0) := by simp [a]
    have h1 := a267610_off 0
    have h2 : A006046 (0 + 2) = 3 := by
      rw [a267610_A 1, a267610_A 0]
      simp [A006046, a267610_odd]
      decide
    rw [h0, h1, h2]
    simp [a267610_odd]
    decide
  | succ n ih =>
    have : a (n + 1) = a n + ((2 * ((n + 1 : ℕ) : ℤ) + 1) - onCount 182 (n + 1)) := by
      simp only [a, Finset.sum_range_succ (n := n + 1)]
    rw [this, ih, a267610_off, show n + 1 + 2 = (n + 2) + 1 by omega, a267610_A (n + 2)]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a267610.main := by
  set B : PowerSeries ℚ := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else 2 * (n : ℚ) - 1)
    with hB
  have hA0 : A006046 0 = 0 := by simp [A006046]
  have hA1 : A006046 1 = 1 := by rw [a267610_A 0, hA0]; simp [a267610_odd]; decide
  have h1 : X ^ 2 * PowerSeries.mk (fun n => (a n : ℚ)) =
      PowerSeries.mk (fun n => (A006046 n : ℚ)) - B := by
    ext n
    rw [coeff_X_pow_mul', map_sub, coeff_mk, hB, coeff_mk]
    rcases n with _ | _ | m
    · simp [hA0]
    · simp [hA1]; norm_num
    · rw [if_pos (by omega), show m + 1 + 1 - 2 = m by omega, coeff_mk, a267610_closed m,
        if_neg (by omega)]
      push_cast
      ring
  have h2 : (1 - X) ^ 2 * B = X * (1 + X) := by
    have hq : (1 - X) ^ 2 * B = B - B * X ^ 1 * C (2 : ℚ) + B * X ^ 2 := by
      simp only [map_ofNat]; ring
    have hr : (X * (1 + X) : PowerSeries ℚ) = X ^ 1 + X ^ 2 := by ring
    rw [hq, hr]
    ext n
    simp only [hB, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
    by_cases hn : n < 3
    · interval_cases n <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      simp [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      ring
  rw [show X ^ 2 * (1 - X) ^ 2 * PowerSeries.mk (fun n => (a n : ℚ)) =
    (1 - X) ^ 2 * (X ^ 2 * PowerSeries.mk (fun n => (a n : ℚ))) by ring, h1, mul_sub, h2]
