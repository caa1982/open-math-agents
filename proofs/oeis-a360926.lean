import OMAStatements.S_oeis_a360926
import Mathlib

open OMA.S_oeis_a360926

theorem OMA.solution : type_of% @OMA.S_oeis_a360926.main := by
  intro ⟨h0, h1⟩ n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [diagonalFormula, if_true, a, T]
    apply Nat.eq_zero_of_le_zero
    exact Nat.sInf_le (show Reaches 0 ((0 : ℕ), (0 : ℕ)) (0, 0) by simp [Reaches])
  · simp only [a, diagonalFormula, if_neg (Nat.pos_iff_ne_zero.mp hn)]
    rw [h1 n n hn, h0 _ (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have ht : triangular m * 2 = m * (m + 1) := by
      unfold triangular
      exact Nat.div_mul_cancel (Nat.even_mul_succ_self m).two_dvd
    have e1 : m * (m + 1) = m * m + m := by ring
    have e2 : (m + 1) ^ 2 = m * m + 2 * m + 1 := by ring
    rw [e2]
    have : 4 * (m + 1 + triangular m) - 3 = 2 * (m * m + 2 * m + 1) + 2 * (m + 1) - 3 := by
      omega
    rw [this]; ring
