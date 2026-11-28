import OMAStatements.S_oeis_a341763
import Mathlib

open OMA.S_oeis_a341763

lemma a341763_cons (n : ℕ) : step n = (n % 10) ^ 3 + step (n / 10) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [step]
  · unfold step
    rw [Nat.digits_def' (by norm_num) hn]
    simp

def a341763_g (n : ℕ) : ℕ :=
  (n % 10) ^ 3 + (n / 10 % 10) ^ 3 + (n / 10 / 10 % 10) ^ 3 + (n / 10 / 10 / 10 % 10) ^ 3

lemma a341763_small (n : ℕ) (h : n < 10000) : step n = a341763_g n := by
  rw [a341763_cons n, a341763_cons (n / 10), a341763_cons (n / 10 / 10),
    a341763_cons (n / 10 / 10 / 10), show n / 10 / 10 / 10 / 10 = 0 by omega]
  simp [step, a341763_g]
  ring

lemma a341763_cube (d : ℕ) (h : d < 10) : d ^ 3 ≤ 729 := by
  have := Nat.pow_le_pow_left (show d ≤ 9 by omega) 3
  simpa using this

lemma a341763_gle (n : ℕ) : a341763_g n ≤ 2916 := by
  unfold a341763_g
  have h1 := a341763_cube (n % 10) (Nat.mod_lt _ (by norm_num))
  have h2 := a341763_cube (n / 10 % 10) (Nat.mod_lt _ (by norm_num))
  have h3 := a341763_cube (n / 10 / 10 % 10) (Nat.mod_lt _ (by norm_num))
  have h4 := a341763_cube (n / 10 / 10 / 10 % 10) (Nat.mod_lt _ (by norm_num))
  omega

lemma a341763_iter (t : ℕ) : ∀ n, n < 10000 → step^[t] n = a341763_g^[t] n := by
  induction t with
  | zero => intro n _; rfl
  | succ t ih =>
    intro n hn
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, a341763_small n hn,
      ih _ (by have := a341763_gle n; omega)]

def a341763_reach : ℕ → ℕ → Bool
  | 0, n => n == 153
  | k + 1, n => n == 153 || a341763_reach k (a341763_g n)

lemma a341763_reach_spec (k : ℕ) : ∀ n, a341763_reach k n = true → ∃ t, a341763_g^[t] n = 153 := by
  induction k with
  | zero =>
    intro n h
    simp only [a341763_reach, beq_iff_eq] at h
    exact ⟨0, h⟩
  | succ k ih =>
    intro n h
    simp only [a341763_reach, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨t, ht⟩ := ih _ h
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩


lemma a341763_c0 : ∀ n < 300, (0 + n) % 3 = 0 → 0 + n = 0 ∨ a341763_reach 13 (0 + n) = true := by
  decide +kernel

lemma a341763_c300 : ∀ n < 300, (300 + n) % 3 = 0 → 300 + n = 0 ∨ a341763_reach 13 (300 + n) = true := by
  decide +kernel

lemma a341763_c600 : ∀ n < 300, (600 + n) % 3 = 0 → 600 + n = 0 ∨ a341763_reach 13 (600 + n) = true := by
  decide +kernel

lemma a341763_c900 : ∀ n < 300, (900 + n) % 3 = 0 → 900 + n = 0 ∨ a341763_reach 13 (900 + n) = true := by
  decide +kernel

lemma a341763_c1200 : ∀ n < 300, (1200 + n) % 3 = 0 → 1200 + n = 0 ∨ a341763_reach 13 (1200 + n) = true := by
  decide +kernel

lemma a341763_c1500 : ∀ n < 300, (1500 + n) % 3 = 0 → 1500 + n = 0 ∨ a341763_reach 13 (1500 + n) = true := by
  decide +kernel

lemma a341763_c1800 : ∀ n < 300, (1800 + n) % 3 = 0 → 1800 + n = 0 ∨ a341763_reach 13 (1800 + n) = true := by
  decide +kernel

lemma a341763_c2100 : ∀ n < 300, (2100 + n) % 3 = 0 → 2100 + n = 0 ∨ a341763_reach 13 (2100 + n) = true := by
  decide +kernel

lemma a341763_c2400 : ∀ n < 300, (2400 + n) % 3 = 0 → 2400 + n = 0 ∨ a341763_reach 13 (2400 + n) = true := by
  decide +kernel

lemma a341763_c2700 : ∀ n < 300, (2700 + n) % 3 = 0 → 2700 + n = 0 ∨ a341763_reach 13 (2700 + n) = true := by
  decide +kernel

lemma a341763_check : ∀ n < 2917, n % 3 = 0 → n = 0 ∨ a341763_reach 13 n = true := by
  intro n hn
  by_cases h0 : n < 300
  · have := a341763_c0 (n - 0) (by omega)
    rw [show 0 + (n - 0) = n by omega] at this
    exact this
  by_cases h300 : n < 600
  · have := a341763_c300 (n - 300) (by omega)
    rw [show 300 + (n - 300) = n by omega] at this
    exact this
  by_cases h600 : n < 900
  · have := a341763_c600 (n - 600) (by omega)
    rw [show 600 + (n - 600) = n by omega] at this
    exact this
  by_cases h900 : n < 1200
  · have := a341763_c900 (n - 900) (by omega)
    rw [show 900 + (n - 900) = n by omega] at this
    exact this
  by_cases h1200 : n < 1500
  · have := a341763_c1200 (n - 1200) (by omega)
    rw [show 1200 + (n - 1200) = n by omega] at this
    exact this
  by_cases h1500 : n < 1800
  · have := a341763_c1500 (n - 1500) (by omega)
    rw [show 1500 + (n - 1500) = n by omega] at this
    exact this
  by_cases h1800 : n < 2100
  · have := a341763_c1800 (n - 1800) (by omega)
    rw [show 1800 + (n - 1800) = n by omega] at this
    exact this
  by_cases h2100 : n < 2400
  · have := a341763_c2100 (n - 2100) (by omega)
    rw [show 2100 + (n - 2100) = n by omega] at this
    exact this
  by_cases h2400 : n < 2700
  · have := a341763_c2400 (n - 2400) (by omega)
    rw [show 2400 + (n - 2400) = n by omega] at this
    exact this
  have := a341763_c2700 (n - 2700) (by omega)
  rw [show 2700 + (n - 2700) = n by omega] at this
  exact this

lemma a341763_cube3 (d : ℕ) : d ^ 3 % 3 = d % 3 := by
  have h := Nat.mod_lt d (show 3 > 0 by norm_num)
  rw [Nat.pow_mod]
  interval_cases h' : d % 3 <;> norm_num

lemma a341763_mod3 (n : ℕ) : step n % 3 = n % 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [step]
    · have h1 := ih (n / 10) (by omega)
      have h2 := a341763_cube3 (n % 10)
      have h3 := a341763_cons n
      omega

lemma a341763_pos (n : ℕ) (hn : 0 < n) : 0 < step n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [a341763_cons n]
    by_cases h : n % 10 = 0
    · have := ih (n / 10) (by omega) (by omega)
      omega
    · have : 0 < (n % 10) ^ 3 := by positivity
      omega

lemma a341763_aux (k : ℕ) : 729 * (k + 5) < 10 ^ (k + 4) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ]
    omega

lemma a341763_lt (n : ℕ) (hn : 2916 < n) : step n < n := by
  have hb : step n ≤ (Nat.digits 10 n).length * 729 := by
    unfold step
    have := List.sum_le_card_nsmul ((Nat.digits 10 n).map fun d => d ^ 3) 729 (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨d, hd, rfl⟩ := hx
      exact a341763_cube d (Nat.digits_lt_base (by norm_num) hd))
    simpa using this
  have hp := Nat.base_pow_length_digits_le 10 n (by norm_num) (by omega)
  set L := (Nat.digits 10 n).length with hL
  by_cases h4 : L ≤ 4
  · omega
  · obtain ⟨k, hk⟩ : ∃ k, L = k + 5 := ⟨L - 5, by omega⟩
    have ha := a341763_aux k
    rw [hk, show k + 5 = (k + 4) + 1 by omega, pow_succ] at hp
    rw [hk] at hb
    nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a341763.main := by
  have h153 : Narcissistic 153 := by norm_num [Narcissistic]
  suffices H : ∀ n : ℕ, 0 < n → 3 ∣ n → ∃ t : ℕ, step^[t] n = 153 by
    intro n hn h3
    obtain ⟨t, ht⟩ := H n hn h3
    exact ⟨t, by rw [ht]; norm_num, by rw [ht]; exact h153⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn h3
    by_cases hs : n < 2917
    · rcases a341763_check n hs (by omega) with h | h
      · omega
      · obtain ⟨t, ht⟩ := a341763_reach_spec 13 n h
        exact ⟨t, by rw [a341763_iter t n (by omega)]; exact ht⟩
    · have hlt := a341763_lt n (by omega)
      have hpos := a341763_pos n hn
      have hm := a341763_mod3 n
      obtain ⟨t, ht⟩ := ih (step n) hlt hpos (by omega)
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩
