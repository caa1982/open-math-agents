import OMAStatements.S_mo_134083
import Mathlib

open OMA.S_mo_134083

theorem OMA.solution : type_of% @OMA.S_mo_134083.main := by
  intro a b dx dy hb hba
  have h : b ^ 2 ≤ a ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right h (sq_nonneg dx)
  have h2 := mul_le_mul_of_nonneg_right h (sq_nonneg dy)
  constructor <;> nlinarith
