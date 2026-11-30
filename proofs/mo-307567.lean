import OMAStatements.S_mo_307567
import Mathlib

open OMA.S_mo_307567

theorem OMA.solution : type_of% @OMA.S_mo_307567.main := by
  intro ε a b c hε hε3 hc h1 h2 h3
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by linarith : (0:ℝ) ≤ 2 * ε),
    mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ 1 + ε),
    mul_nonneg (by linarith : (0:ℝ) ≤ 1 - 3 * ε) (by linarith : (0:ℝ) ≤ 1 - c)]
