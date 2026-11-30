import OMAStatements.S_mo_123038
import Mathlib

open OMA.S_mo_123038

theorem OMA.solution : type_of% @OMA.S_mo_123038.main := by
  intro x y h
  have hD : 1 - x ^ 2 - y ^ 2 ≠ 0 := by linarith
  have e : 1 + (x ^ 2 + y ^ 2) / (1 - x ^ 2 - y ^ 2) = 1 / (1 - x ^ 2 - y ^ 2) := by
    field_simp
    ring
  rw [e, show (1 - y ^ 2) * (1 - x ^ 2) - (x * y) ^ 2 = 1 - x ^ 2 - y ^ 2 by ring]
  field_simp
