import OMAStatements.S_mo_356183
import Mathlib

open OMA.S_mo_356183

theorem OMA.solution : type_of% @OMA.S_mo_356183.main := by
  intro c₁ c₂ u v h1 h12 _ _
  unfold objective
  have hA := Real.exp_pos u
  have hB := Real.exp_pos v
  have hBB : Real.exp v < Real.exp (v + 1) := Real.exp_lt_exp.mpr (by linarith)
  have hB' := Real.exp_pos (v + 1)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have key : (c₁ * Real.exp u + c₂ * Real.exp (v + 1)) * (Real.exp u + Real.exp v) -
      (c₁ * Real.exp u + c₂ * Real.exp v) * (Real.exp u + Real.exp (v + 1)) =
      (c₂ - c₁) * Real.exp u * (Real.exp (v + 1) - Real.exp v) := by ring
  have : 0 < (c₂ - c₁) * Real.exp u * (Real.exp (v + 1) - Real.exp v) := by
    apply mul_pos (mul_pos (by linarith) hA) (by linarith)
  linarith
