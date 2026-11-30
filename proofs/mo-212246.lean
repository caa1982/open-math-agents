import OMAStatements.S_mo_212246
import Mathlib

open OMA.S_mo_212246

theorem OMA.solution : type_of% @OMA.S_mo_212246.main := by
  intro H _ _ x y
  have h := parallelogram_law_with_norm ℝ x y
  rw [show -x + y = -(x - y) by abel, show -x - y = -(x + y) by abel, norm_neg, norm_neg]
  simp only [sq]
  linarith [h]
