import OMAStatements.S_mo_307820
import Mathlib

open OMA.S_mo_307820

theorem OMA.solution : type_of% @OMA.S_mo_307820.main := by
  intro N hN
  refine ⟨5 * N + 2, by linarith, fun z hz => ?_, ?_⟩
  · rcases mul_eq_zero.1 hz with h | h
    · exfalso
      have : (5 * N + 2 : ℝ) = 0 := by exact_mod_cast h
      linarith
    · linear_combination h
  · rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    nlinarith [hN, sq_nonneg N, mul_nonneg hN (sq_nonneg N)]
