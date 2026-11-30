import OMAStatements.S_mo_286840
import Mathlib

open OMA.S_mo_286840

theorem OMA.solution : type_of% @OMA.S_mo_286840.main := by
  intro p a₁ a₂ b₁ b₂ hp hp1
  have h1 : (0 : ℝ) < 1 - p := by linarith
  have e1 : p ^ (a₁ + b₂ - 2) = p ^ (a₁ - 1) * p ^ (b₂ - 1) := by
    rw [← Real.rpow_add hp]; ring_nf
  have e2 : (1 - p) ^ (b₁ + a₂ - 2) = (1 - p) ^ (b₁ - 1) * (1 - p) ^ (a₂ - 1) := by
    rw [← Real.rpow_add h1]; ring_nf
  show p ^ (a₁ - 1) * (1 - p) ^ (b₁ - 1) * ((1 - p) ^ (a₂ - 1) * p ^ (b₂ - 1)) =
    p ^ (a₁ + b₂ - 2) * (1 - p) ^ (b₁ + a₂ - 2)
  rw [e1, e2]
  ring
