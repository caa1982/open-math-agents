import OMAStatements.S_oeis_a290251
import Mathlib

open OMA.S_oeis_a290251

def ones (n : ℕ) : ℕ := (Nat.digits 2 n).count 1
def zeros (n : ℕ) : ℕ := (Nat.digits 2 n).count 0

theorem dig (x e : ℕ) (he : e < 2) (hx : 0 < 2 * x + e) :
    Nat.digits 2 (2 * x + e) = e :: Nat.digits 2 x := by
  rw [Nat.digits_def' (by norm_num) hx]
  congr 1
  · omega
  · congr 1; omega

theorem ones_step (x e : ℕ) (he : e < 2) : ones (2 * x + e) = e + ones x := by
  rcases Nat.eq_zero_or_pos (2 * x + e) with h | h
  · have hx : x = 0 := by omega
    have he0 : e = 0 := by omega
    subst hx; subst he0; simp [ones]
  · unfold ones
    rw [dig x e he h]
    interval_cases e <;> simp; omega

theorem zeros_step (x e : ℕ) (he : e < 2) (hx : 0 < x) : zeros (2 * x + e) = (1 - e) + zeros x := by
  unfold zeros
  rw [dig x e he (by omega)]
  interval_cases e <;> simp; omega

theorem ones_le (L r : ℕ) (hr : r < 2 ^ L) : ones r ≤ L := by
  induction L generalizing r with
  | zero => simp at hr; subst hr; simp [ones]
  | succ L ih =>
    obtain ⟨q, d, hd, rfl⟩ : ∃ q d, d < 2 ∧ r = 2 * q + d := ⟨r / 2, r % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    rw [ones_step q d hd]
    have := ih q (by rw [pow_succ] at hr; omega)
    omega

theorem zeros_top (L r : ℕ) (hr : r < 2 ^ L) : zeros (2 ^ L + r) = L - ones r := by
  induction L generalizing r with
  | zero => simp at hr; subst hr; simp [zeros, ones]
  | succ L ih =>
    obtain ⟨q, d, hd, rfl⟩ : ∃ q d, d < 2 ∧ r = 2 * q + d := ⟨r / 2, r % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    have hq : q < 2 ^ L := by rw [pow_succ] at hr; omega
    rw [show 2 ^ (L + 1) + (2 * q + d) = 2 * (2 ^ L + q) + d by ring,
      zeros_step _ d hd (by positivity), ih q hq, ones_step q d hd]
    have := ones_le L q hq
    omega

theorem compl (L r : ℕ) (hr : r < 2 ^ L) : ones (2 ^ L - 1 - r) = L - ones r := by
  induction L generalizing r with
  | zero => simp at hr; subst hr; simp [ones]
  | succ L ih =>
    obtain ⟨q, d, hd, rfl⟩ : ∃ q d, d < 2 ∧ r = 2 * q + d := ⟨r / 2, r % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    have hq : q < 2 ^ L := by rw [pow_succ] at hr; omega
    have hp : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    rw [show 2 ^ (L + 1) - 1 - (2 * q + d) = 2 * (2 ^ L - 1 - q) + (1 - d) by rw [pow_succ]; omega,
      ones_step _ (1 - d) (by omega), ih q hq, ones_step q d hd]
    have := ones_le L q hq
    omega

theorem Tval (n k : ℕ) (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ 2 ^ (n - 1)) :
    T n k = 1 + (n - 1) - ones (k - 1) := by
  have hp : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  unfold T a rowStart
  rw [if_neg (show n ≠ 0 by omega), if_neg (show 2 ^ (n - 1) + k - 1 ≠ 0 by omega), show 2 ^ (n - 1) + k - 1 = 2 ^ (n - 1) + (k - 1) by omega,
    ← zeros, zeros_top (n - 1) (k - 1) (by omega)]
  have := ones_le (n - 1) (k - 1) (by omega)
  omega

theorem fr_mem (k : ℕ) (hk : 1 ≤ k) : k ≤ rowLen (firstRow k) := by
  have hk' : k ≤ rowLen k := by
    unfold rowLen
    rw [if_neg (by omega)]
    have := @Nat.lt_two_pow_self (k - 1)
    omega
  have hne : ({n : ℕ | k ≤ rowLen n}).Nonempty := ⟨k, hk'⟩
  exact Nat.sInf_mem hne

theorem OMA.solution : type_of% @OMA.S_oeis_a290251.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk ⟨j, hj⟩ m
    subst hj
    have hj1 : 1 ≤ j := by
      rcases j with _ | j
      · simp at hk
      · omega
    have hN : firstRow (2 ^ j) = j + 1 := by
      apply le_antisymm
      · apply Nat.sInf_le
        show 2 ^ j ≤ rowLen (j + 1)
        simp [rowLen]
      · have h := fr_mem (2 ^ j) Nat.one_le_two_pow
        by_contra hlt
        push Not at hlt
        unfold rowLen at h
        split_ifs at h with h0
        · have : 2 ≤ 2 ^ j := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
          omega
        · have : 2 ^ (firstRow (2 ^ j) - 1) < 2 ^ j := Nat.pow_lt_pow_right (by norm_num) (by omega)
          omega
    rw [hN, Tval _ _ (by omega) Nat.one_le_two_pow (by
      rw [show j + 1 + m - 1 = j + m by omega]
      exact Nat.pow_le_pow_right (by norm_num) (by omega))]
    have := compl j 0 (by positivity)
    simp only [Nat.sub_zero] at this
    rw [this]
    simp [ones]
    omega
  · intro k hk m
    have h := fr_mem k hk
    rcases Nat.eq_zero_or_pos (firstRow k) with h0 | h0
    · rw [h0] at h ⊢
      simp [rowLen] at h
      have hk1 : k = 1 := by omega
      subst hk1
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm; rfl
      · rw [zero_add, Tval m 1 hm le_rfl Nat.one_le_two_pow]
        simp [T, a, rowStart, ones]
        omega
    · unfold rowLen at h
      rw [if_neg (by omega)] at h
      rw [Tval _ _ (by omega) hk (by
        calc k ≤ 2 ^ (firstRow k - 1) := h
          _ ≤ 2 ^ (firstRow k + m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)),
        Tval _ _ h0 hk h]
      have := ones_le (firstRow k - 1) (k - 1) (by omega)
      omega
  · intro n hn k hk hkn
    rw [Tval n k hn hk hkn]
    unfold b
    rw [show 2 ^ (n - 1) - k + 1 - 1 = 2 ^ (n - 1) - 1 - (k - 1) by omega, ← ones,
      compl (n - 1) (k - 1) (by omega)]
    have := ones_le (n - 1) (k - 1) (by omega)
    omega
