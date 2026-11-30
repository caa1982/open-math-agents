import OMAStatements.S_mo_129285
import Mathlib

open OMA.S_mo_129285

theorem OMA.solution : type_of% @OMA.S_mo_129285.main := by
  intro R _ a b
  simp only [mul_neg, neg_mul, neg_neg]
  abel
