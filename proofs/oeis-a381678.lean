import OMAStatements.S_oeis_a381678
import Mathlib

open OMA.S_oeis_a381678

theorem OMA.solution : type_of% @OMA.S_oeis_a381678.main := by
  unfold a
  have h : ¬ ∃ k : ℕ, ones k = 0 := by
    rintro ⟨k, hk⟩
    unfold ones at hk
    have h11 : 11 ^ k % 10 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have hpos : 11 ^ k ≠ 0 := by positivity
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hpos), h11] at hk
    simp at hk
  rw [dif_neg h]
