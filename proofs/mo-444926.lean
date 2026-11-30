import OMAStatements.S_mo_444926
import Mathlib

open OMA.S_mo_444926

theorem OMA.solution : type_of% @OMA.S_mo_444926.main := by
  intro α ha m n p q h
  have hnq : n = q := by
    by_contra hne
    have hd : ((n : ℝ) ^ 2 - (q : ℝ) ^ 2) ≠ 0 := by
      intro h0
      apply hne
      have h1 : ((n ^ 2 : ℕ) : ℝ) = ((q ^ 2 : ℕ) : ℝ) := by push_cast; linarith
      exact Nat.pow_left_injective two_ne_zero (by exact_mod_cast h1)
    apply ha
    refine ⟨((p : ℚ) ^ 2 - (m : ℚ) ^ 2) / ((n : ℚ) ^ 2 - (q : ℚ) ^ 2), ?_⟩
    push_cast
    rw [div_eq_iff hd]
    linear_combination (-1 : ℝ) * h
  subst hnq
  have h1 : ((m ^ 2 : ℕ) : ℝ) = ((p ^ 2 : ℕ) : ℝ) := by push_cast; linarith
  exact ⟨Nat.pow_left_injective two_ne_zero (by exact_mod_cast h1), rfl⟩
