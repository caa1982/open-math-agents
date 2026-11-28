import OMAStatements.S_oeis_a267442
import Mathlib

open OMA.S_oeis_a267442

def S : ℕ → ℤ → Bool
  | 0, x => x == 0
  | n + 1, x => xor (S n (x - 1)) (S n (x + 1))

theorem Ssymm (n : ℕ) : ∀ x, S n (-x) = S n x := by
  induction n with
  | zero => intro x; simp [S]
  | succ n ih =>
    intro x
    simp only [S]
    rw [show -x - 1 = -(x + 1) by ring, show -x + 1 = -(x - 1) by ring, ih, ih, Bool.xor_comm]

theorem Spar (n : ℕ) : ∀ x : ℤ, ((n : ℤ) + x) % 2 = 1 → S n x = false := by
  induction n with
  | zero => intro x hx; simp only [S]; simp; omega
  | succ n ih =>
    intro x hx
    simp only [S]
    push_cast at hx
    rw [ih (x - 1) (by omega), ih (x + 1) (by omega)]
    rfl

def rule126 (l c r : Bool) : Bool := !((l == c) && (c == r))

def Zf (n : ℕ) (x : ℤ) : Bool :=
  if 0 < x then S n x || S n (x + 1) else if x < 0 then S n x || S n (x - 1) else S n 0 || S n 1

theorem Z0 (n : ℕ) : Zf n 0 = (S n 0 || S n 1) := by simp [Zf]

theorem ZfP (n : ℕ) (y : ℤ) (hy : 0 < y) : Zf n y = (S n y || S n (y + 1)) := by
  simp [Zf, hy]
theorem ZfN (n : ℕ) (y : ℤ) (hy : y < 0) : Zf n y = (S n y || S n (y - 1)) := by
  simp [Zf, hy, show ¬ (0 < y) by omega]
theorem SS (n : ℕ) (y : ℤ) : S (n + 1) y = xor (S n (y - 1)) (S n (y + 1)) := rfl

theorem Bpos (b c d e : Bool) (h : (b = false ∧ d = false) ∨ (c = false ∧ e = false)) :
    rule126 (b || c) (c || d) (d || e) = (xor b d || xor c e) := by
  revert h; cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem Bneg (a b c d : Bool) (h : (b = false ∧ d = false) ∨ (a = false ∧ c = false)) :
    rule126 (b || a) (c || b) (d || c) = (xor b d || xor a c) := by
  revert h; cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem B0 (s0 s1 s2 : Bool) (h : s1 = false ∨ (s0 = false ∧ s2 = false)) :
    rule126 (s1 || s2) (s0 || s1) (s1 || s2) = (xor s1 s1 || xor s0 s2) := by
  revert h; cases s0 <;> cases s1 <;> cases s2 <;> decide

theorem cZ (n : ℕ) : ∀ x, cell rule126 n x = Zf n x := by
  induction n with
  | zero =>
    intro x
    simp only [cell, Zf, S]
    rcases lt_trichotomy x 0 with h | h | h
    · rw [if_neg (by omega), if_pos h]
      have : x ≠ 0 := by omega
      have : x - 1 ≠ 0 := by omega
      simp [*]
    · subst h; simp
    · rw [if_pos h]
      have : x ≠ 0 := by omega
      have : x + 1 ≠ 0 := by omega
      simp [*]
  | succ n ih =>
    intro x
    simp only [cell, ih]
    rcases (show x ≤ -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ 2 ≤ x by omega) with h | h | h | h | h
    · rw [ZfN n (x - 1) (by omega), ZfN n x (by omega), ZfN n (x + 1) (by omega),
        ZfN (n + 1) x (by omega), SS, SS, show x - 1 + 1 = x by ring, show x + 1 - 1 = x by ring,
        show x - 1 - 1 = x - 2 by ring]
      apply Bneg
      rcases Int.emod_two_eq_zero_or_one ((n : ℤ) + x) with hp | hp
      · exact Or.inl ⟨Spar n _ (by omega), Spar n _ (by omega)⟩
      · exact Or.inr ⟨Spar n _ (by omega), Spar n _ (by omega)⟩
    · subst h
      rw [ZfN n (-1 - 1) (by omega), ZfN n (-1) (by omega), show (-1 : ℤ) + 1 = 0 by ring, Z0,
        ZfN (n + 1) (-1) (by omega), SS, SS]
      norm_num only
      rw [show S n 1 = S n (-1) from by rw [show (-1 : ℤ) = -(1) by ring, Ssymm]]
      apply Bneg
      rcases Int.emod_two_eq_zero_or_one ((n : ℤ) + 1) with hp | hp
      · exact Or.inl ⟨Spar n _ (by omega), Spar n _ (by omega)⟩
      · exact Or.inr ⟨Spar n _ (by omega), Spar n _ (by omega)⟩
    · subst h
      rw [ZfN n (0 - 1) (by omega), Z0, ZfP n (0 + 1) (by omega), Z0, SS, SS]
      norm_num only
      rw [show S n (-1) = S n 1 from by rw [show (-1 : ℤ) = -(1) by ring, Ssymm],
        show S n (-2) = S n 2 from by rw [show (-2 : ℤ) = -(2) by ring, Ssymm]]
      apply B0
      rcases Int.emod_two_eq_zero_or_one ((n : ℤ)) with hp | hp
      · exact Or.inl (Spar n _ (by omega))
      · exact Or.inr ⟨Spar n _ (by omega), Spar n _ (by omega)⟩
    · subst h
      rw [show (1 : ℤ) - 1 = 0 by ring, Z0, ZfP n 1 (by omega), ZfP n (1 + 1) (by omega),
        ZfP (n + 1) 1 (by omega), SS, SS]
      norm_num only
      apply Bpos
      rcases Int.emod_two_eq_zero_or_one ((n : ℤ)) with hp | hp
      · exact Or.inr ⟨Spar n _ (by omega), Spar n _ (by omega)⟩
      · exact Or.inl ⟨Spar n _ (by omega), Spar n _ (by omega)⟩
    · rw [ZfP n (x - 1) (by omega), ZfP n x (by omega), ZfP n (x + 1) (by omega),
        ZfP (n + 1) x (by omega), SS, SS, show x - 1 + 1 = x by ring, show x + 1 - 1 = x by ring,
        show x + 1 + 1 = x + 2 by ring]
      apply Bpos
      rcases Int.emod_two_eq_zero_or_one ((n : ℤ) + x) with hp | hp
      · exact Or.inl ⟨Spar n _ (by omega), Spar n _ (by omega)⟩
      · exact Or.inr ⟨Spar n _ (by omega), Spar n _ (by omega)⟩

theorem r129n (a b c : Bool) : rule129 (!a) (!b) (!c) = !rule126 a b c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem comp (n : ℕ) (hn : 1 ≤ n) : ∀ x, cell rule129 n x = !cell rule126 n x := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro x
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp only [cell]
      cases (x - 1 == 0) <;> cases (x == 0) <;> cases (x + 1 == 0) <;> rfl
    · simp only [cell] at ih ⊢
      rw [ih h, ih h, ih h, r129n]

theorem S2 (n : ℕ) (x : ℤ) : S (n + 2) x = xor (S n (x - 2)) (S n (x + 2)) := by
  rw [SS, SS, SS, show x - 1 - 1 = x - 2 by ring, show x - 1 + 1 = x by ring,
    show x + 1 - 1 = x by ring, show x + 1 + 1 = x + 2 by ring]
  cases S n (x - 2) <;> cases S n x <;> cases S n (x + 2) <;> rfl

theorem Sdouble (n : ℕ) : ∀ x : ℤ, S (2 * n) (2 * x) = S n x := by
  induction n with
  | zero => intro x; simp [S]
  | succ n ih =>
    intro x
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, S2, show 2 * x - 2 = 2 * (x - 1) by ring,
      show 2 * x + 2 = 2 * (x + 1) by ring, ih, ih, SS]

theorem Szero (m : ℕ) (hm : 1 ≤ m) : S m 0 = false := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hk : 1 ≤ k := by omega
      have := Sdouble k 0
      rw [mul_zero] at this
      rw [this, ih k (by omega) hk]
    · exact Spar _ _ (by push_cast; omega)

theorem pow2odd (j : ℕ) (h : (2 ^ j) % 2 = 1) : j = 0 := by
  rcases j with _ | j
  · rfl
  · rw [pow_succ] at h; omega

theorem Sone (m : ℕ) : S (2 * m + 1) 1 = true ↔ ∃ j, m + 1 = 2 ^ j := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [SS, show (1 : ℤ) - 1 = 0 by ring, show (1 : ℤ) + 1 = 2 * 1 by ring]
    have e0 := Sdouble m 0
    rw [mul_zero] at e0
    rw [e0, Sdouble]
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      simp [S]
      exact ⟨0, rfl⟩
    · rw [Szero m h]
      simp only [Bool.false_xor]
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · rw [Spar _ _ (by push_cast; omega)]
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨j, hj⟩
        have := pow2odd j (by omega)
        subst this; omega
      · rw [ih k (by omega)]
        constructor
        · rintro ⟨j, hj⟩; exact ⟨j + 1, by rw [pow_succ]; omega⟩
        · rintro ⟨j, hj⟩
          rcases j with _ | j
          · simp at hj
          · exact ⟨j, by rw [pow_succ] at hj; omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a267442.main := by
  intro n hn
  rw [comp n hn, cZ, Z0, Szero n hn, Bool.false_or]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [Spar _ _ (by push_cast; omega)]
    simp only [Bool.not_false, Bool.true_eq_false, false_iff]
    rintro ⟨j, hj⟩
    have := pow2odd j (by omega)
    subst this; omega
  · have := Sone m
    constructor
    · intro h
      have h' : S (2 * m + 1) 1 = true := by
        cases hs : S (2 * m + 1) 1
        · rw [hs] at h; simp at h
        · rfl
      obtain ⟨j, hj⟩ := this.mp h'
      exact ⟨j + 1, by rw [pow_succ]; omega⟩
    · rintro ⟨j, hj⟩
      rcases j with _ | j
      · simp at hj
      · have : S (2 * m + 1) 1 = true := this.mpr ⟨j, by rw [pow_succ] at hj; omega⟩
        rw [this]; rfl
