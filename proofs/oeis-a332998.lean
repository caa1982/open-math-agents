import OMAStatements.S_oeis_a332998
import Mathlib

open OMA.S_oeis_a332998

theorem node_step (p d : ℕ) (hp : 1 ≤ p) (hd : d < 2) :
    node (2 * p + d) = if d = 0 then twice (node p) else shifted (node p) := by
  rw [node, if_neg (by omega)]
  have h1 : (2 * p + d) % 2 = d := by omega
  have h2 : (2 * p + d) / 2 = p := by omega
  rw [h1, h2]

theorem node1 : node 1 = ⟨1, 0, 0⟩ := by
  rw [node]; simp

theorem node2 : node 2 = ⟨2, 0, 0⟩ := by
  have := node_step 1 0 le_rfl (by norm_num)
  simp only [show 2 * 1 + 0 = 2 by norm_num, ↓reduceIte, node1, twice] at this
  exact this

theorem node3 : node 3 = ⟨0, 1, 1⟩ := by
  have := node_step 1 1 le_rfl (by norm_num)
  simp only [show 2 * 1 + 1 = 3 by norm_num, show (1 : ℕ) ≠ 0 by norm_num, if_false, node1,
    shifted] at this
  exact this

def NInv (j : ℕ) : Prop :=
  ((node j).hits = 0 ∧ (node j).threes % 2 = 0) ∨ j = 3 ∨ (1 ≤ (node j).hits ∧ (
    ((node j).other % 2 = 1 ∧ (node j).threes % 2 = 1 ∧ 7 * 2 ^ (node j).hits ≤ 2 * (j + 1)) ∨
    ((node j).other % 2 = 0 ∧ (node j).threes % 2 = 1 ∧ 8 * 2 ^ (node j).hits ≤ 2 * (j + 1)) ∨
    ((node j).other % 2 = 1 ∧ (node j).threes % 2 = 0 ∧ 16 * 2 ^ (node j).hits ≤ 2 * (j + 1) + 16) ∨
    ((node j).other % 2 = 0 ∧ (node j).threes % 2 = 0 ∧ 24 * 2 ^ (node j).hits ≤ 2 * (j + 1) + 18)))

theorem inv_all (j : ℕ) (hj : 1 ≤ j) : NInv j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases (by omega : j = 1 ∨ 2 ≤ j) with h1 | h2
    · subst h1; left; rw [node1]; simp
    obtain ⟨p, d, hd, rfl⟩ : ∃ p d, d < 2 ∧ j = 2 * p + d := ⟨j / 2, j % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    have hp : 1 ≤ p := by omega
    have ihp := ih p (by omega) hp
    unfold NInv
    rw [node_step p d hp hd]
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
    · simp only [↓reduceIte, twice]
      unfold NInv at ihp
      set s := node p with hs
      have hP : 1 ≤ 2 ^ s.hits := Nat.one_le_two_pow
      rcases ihp with ⟨h0, ht⟩ | h3 | ⟨hh, hc⟩
      · left; exact ⟨h0, ht⟩
      · subst h3
        rw [hs, node3]
        right; right
        refine ⟨by norm_num, ?_⟩
        left; norm_num
      · right; right
        refine ⟨hh, ?_⟩
        have hP2 : 2 ≤ 2 ^ s.hits := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ s.hits := Nat.pow_le_pow_right (by norm_num) hh
        omega
    · simp only [↓reduceIte, one_ne_zero, shifted]
      unfold NInv at ihp
      set s := node p with hs
      have hP : 1 ≤ 2 ^ s.hits := Nat.one_le_two_pow
      have hpow : 2 ^ (s.hits + s.other % 2) = if s.other % 2 = 1 then 2 * 2 ^ s.hits else 2 ^ s.hits := by
        rcases Nat.mod_two_eq_zero_or_one s.other with h | h <;> rw [h] <;> simp [pow_succ, mul_comm]
      rw [hpow]
      rcases ihp with ⟨h0, ht⟩ | h3 | ⟨hh, hc⟩
      · rcases Nat.mod_two_eq_zero_or_one s.other with ho | ho
        · left; exact ⟨by omega, ho⟩
        · -- p is not 1? if p = 1 then child is 3
          rcases (by omega : p = 1 ∨ 2 ≤ p) with hp1 | hp2
          · right; left; omega
          · rcases (by omega : p = 2 ∨ p = 3 ∨ 4 ≤ p) with hp2' | hp3 | hp4
            · subst hp2'; rw [hs, node2] at ho; simp at ho
            · subst hp3; rw [hs, node3] at h0; simp at h0
            · right; right
              refine ⟨by omega, ?_⟩
              right; left
              rw [if_pos ho, h0]
              refine ⟨ht, ho, ?_⟩
              simp
              omega
      · subst h3
        rw [hs, node3]
        right; right
        refine ⟨by norm_num, ?_⟩
        right; right; left
        norm_num
      · right; right
        refine ⟨by omega, ?_⟩
        have hP2 : 2 ≤ 2 ^ s.hits := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ s.hits := Nat.pow_le_pow_right (by norm_num) hh
        split_ifs with ho <;> omega

theorem node_x (k : ℕ) : (node (7 * 2 ^ k - 1)).hits = k + 1 ∧ (node (7 * 2 ^ k - 1)).other % 2 = 1 ∧
    (node (7 * 2 ^ k - 1)).threes % 2 = 1 := by
  induction k with
  | zero =>
    have := node_step 3 0 (by norm_num) (by norm_num)
    simp only [show 2 * 3 + 0 = 6 by norm_num, ↓reduceIte, node3, twice] at this
    simp only [pow_zero, mul_one, show 7 - 1 = 6 by norm_num, this]
    norm_num
  | succ k ih =>
    have hk : 7 * 2 ^ (k + 1) - 1 = 2 * (7 * 2 ^ k - 1) + 1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have h1 : 1 ≤ 7 * 2 ^ k - 1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    rw [hk, node_step _ 1 h1 (by norm_num)]
    simp only [show (1 : ℕ) ≠ 0 by norm_num, if_false, shifted]
    obtain ⟨a1, a2, a3⟩ := ih
    refine ⟨?_, a3, a2⟩
    rw [a1, a2]

theorem OMA.solution : type_of% @OMA.S_oeis_a332998.main := by
  intro n hn
  constructor
  · have := (node_x (n - 1)).1
    unfold a
    rw [this]; omega
  · intro j hj hjn
    unfold a at hjn
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      rw [node] at hjn
      simp at hjn
      omega
    have hI := inv_all j hpos
    unfold NInv at hI
    rw [hjn] at hI
    have hP : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hP4 : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    rcases hI with ⟨h0, -⟩ | h3 | ⟨-, hc⟩
    · omega
    · subst h3
      rw [node3] at hjn
      simp at hjn
      omega
    · omega
