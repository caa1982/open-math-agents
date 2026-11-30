import OMAStatements.S_mo_371274
import Mathlib

open OMA.S_mo_371274
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_371274.main := by
  intro m n X W B h
  have key : ((X + W) * B * (X + W).transpose) * (X + W) = X + W := by
    rw [Matrix.mul_assoc ((X + W) * B), Matrix.mul_assoc (X + W), h, Matrix.mul_one]
  rw [Matrix.mul_add] at key
  rw [eq_sub_iff_add_eq]
  exact key
