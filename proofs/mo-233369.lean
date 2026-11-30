import OMAStatements.S_mo_233369
import Mathlib

open OMA.S_mo_233369

theorem OMA.solution : type_of% @OMA.S_mo_233369.main := by
  intro n A B hAB i j h
  by_contra hij
  have e1 : (A * B) i i = (A * B) j i := by
    simp only [Matrix.mul_apply, h]
  rw [hAB, Matrix.one_apply_eq, Matrix.one_apply_ne (Ne.symm hij)] at e1
  exact one_ne_zero e1
