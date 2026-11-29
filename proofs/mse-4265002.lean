import OMAStatements.S_mse_4265002
import Mathlib

open OMA.S_mse_4265002

theorem OMA.solution : type_of% @OMA.S_mse_4265002.main := by
  intro n q s t i k hi h₁ h₂ h₃
  constructor
  · have e1 : q * t = i * q ^ (k + 1) := by rw [← h₂]; ring
    have e2 : 2 * (q - 1) * n ^ 2 = i * (q ^ (k + 1) - 1) := by
      linear_combination i * h₃ - (q - 1) * h₁
    rw [e1, e2]; ring
  · rw [eq_div_iff (mul_ne_zero two_ne_zero hi)]
    have : i ^ 2 * s = i * (2 * n ^ 2) := by rw [← h₁]; ring
    rw [this, ← h₂]; ring
