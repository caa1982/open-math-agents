import OMAStatements.S_oeis_a348175
import Mathlib

open OMA.S_oeis_a348175

def pb : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, k => k % 2 :: pb n (k / 2)

theorem pb_length (n k : ℕ) : (pb n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [pb, ih]

theorem pb_lt (n k : ℕ) : ∀ x ∈ pb n k, x < 2 := by
  induction n generalizing k with
  | zero => simp [pb]
  | succ n ih =>
    intro x hx
    simp only [pb, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ (by norm_num)
    · exact ih _ x hx

theorem L1 (n : ℕ) : ∀ k, k < 2 ^ n → Nat.digits 2 (k + 2 ^ n) = pb n k ++ [1] := by
  induction n with
  | zero => intro k hk; rw [show k = 0 by simpa using hk]; simp [pb]
  | succ n ih =>
    intro k hk
    rw [Nat.digits_def' (by norm_num) (by positivity)]
    have e1 : (k + 2 ^ (n + 1)) % 2 = k % 2 := by rw [pow_succ]; omega
    have e2 : (k + 2 ^ (n + 1)) / 2 = k / 2 + 2 ^ n := by rw [pow_succ]; omega
    rw [e1, e2, ih (k / 2) (by rw [pow_succ] at hk; omega)]
    rfl

def R (n k : ℕ) : ℕ := Nat.ofDigits 2 (pb n k).reverse

theorem L2 (n k : ℕ) (hk : k < 2 ^ n) : A030109 (2 ^ n + k) = R n k := by
  unfold A030109 R
  rw [add_comm, L1 n k hk, List.reverse_append]
  simp [Nat.ofDigits_cons]

theorem L3 (n k : ℕ) : R (n + 1) k = R n (k / 2) + (k % 2) * 2 ^ n := by
  unfold R
  simp only [pb, List.reverse_cons, Nat.ofDigits_append, List.length_reverse, pb_length,
    Nat.ofDigits_singleton]
  ring

theorem L4 (n k : ℕ) : R n k < 2 ^ n := by
  unfold R
  have := Nat.ofDigits_lt_base_pow_length (b := 2) (l := (pb n k).reverse) (by norm_num)
    (fun x hx => pb_lt n k x (List.mem_reverse.mp hx))
  rwa [List.length_reverse, pb_length] at this

theorem pb_zero_sum (n : ℕ) : (pb n 0).sum = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pb, ih]

theorem pb_sum (n : ℕ) : ∀ m, (pb n m).sum = (Nat.digits 2 m).sum ∨ 2 ^ n ≤ m := by
  induction n with
  | zero => intro m; rcases Nat.eq_zero_or_pos m with h | h
            · left; subst h; rfl
            · right; simp only [pow_zero]; omega
  | succ n ih =>
    intro m
    rcases Nat.eq_zero_or_pos m with h | h
    · left; subst h; simp [pb_zero_sum]
    · rcases ih (m / 2) with h' | h'
      · left
        rw [Nat.digits_def' (by norm_num) h]
        simp only [pb, List.sum_cons, h']
      · right; rw [pow_succ]; omega

theorem L5 (n m : ℕ) (hm : m < 2 ^ n) : (Nat.digits 2 (m + 2 ^ n)).sum = (Nat.digits 2 m).sum + 1 := by
  rw [L1 n m hm, List.sum_append]
  rcases pb_sum n m with h | h
  · rw [h]; simp
  · omega

theorem Aeven (x : ℕ) : A119733 (2 * x) = 2 * A119733 x := by
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h; rw [A119733]; simp
  · rw [A119733]
    simp only [show 2 * x ≠ 0 by omega, dite_false, show 2 * x % 2 = 0 by omega, if_true,
      show 2 * x / 2 = x by omega]

theorem Aodd (x : ℕ) : A119733 (2 * x + 1) = 2 * A119733 x + 3 ^ (Nat.digits 2 x).sum := by
  rw [A119733]
  simp only [show 2 * x + 1 ≠ 0 by omega, dite_false, show (2 * x + 1) % 2 = 1 by omega,
    show (1 : ℕ) ≠ 0 by omega, if_false, show (2 * x + 1 - 1) / 2 = x by omega]

theorem P (n : ℕ) : ∀ m, m < 2 ^ n → A119733 (m + 2 ^ n) = 3 * A119733 m + 2 ^ n := by
  induction n with
  | zero =>
    intro m hm
    rw [show m = 0 by simpa using hm]
    have := Aodd 0
    simp only [mul_zero, zero_add] at this
    rw [show (0 : ℕ) + 2 ^ 0 = 1 by rfl, this, show A119733 0 = 0 by rw [A119733]; simp]
    simp
  | succ n ih =>
    intro m hm
    obtain ⟨x, b, hb, rfl⟩ : ∃ x b, b < 2 ∧ m = 2 * x + b := ⟨m / 2, m % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    have hx : x < 2 ^ n := by rw [pow_succ] at hm; omega
    interval_cases b
    · rw [show 2 * x + 0 + 2 ^ (n + 1) = 2 * (x + 2 ^ n) by rw [pow_succ]; ring, Aeven, ih x hx,
        add_zero, Aeven]
      rw [pow_succ]; ring
    · rw [show 2 * x + 1 + 2 ^ (n + 1) = 2 * (x + 2 ^ n) + 1 by rw [pow_succ]; ring, Aodd, ih x hx,
        Aodd, L5 n x hx]
      rw [pow_succ, pow_succ]; ring

theorem TR (n : ℕ) : ∀ k, k < 2 ^ n → T n k = A119733 (R n k) := by
  induction n with
  | zero =>
    intro k hk
    rw [show k = 0 by simpa using hk]
    simp [T, R, pb, A119733]
  | succ n ih =>
    intro k hk
    have hk2 : k / 2 < 2 ^ n := by rw [pow_succ] at hk; omega
    rw [L3]
    simp only [T]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [if_pos h, h, zero_mul, add_zero, ih _ hk2]
    · rw [if_neg (by omega), h, one_mul, show (k - 1) / 2 = k / 2 by omega, ih _ hk2,
        P n _ (L4 n _)]

theorem OMA.solution : type_of% @OMA.S_oeis_a348175.main := by
  intro n k hk
  rw [L2 n k hk, TR n k hk]
