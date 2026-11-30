import OMAStatements.S_mo_279941
import Mathlib

open OMA.S_mo_279941

theorem OMA.solution : type_of% @OMA.S_mo_279941.main := by
  intro P Q F hP hQ hPQ t
  simp only [F, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at *
  linear_combination (1 - t) * hP + (t ^ 2 - t) * hQ + t * hPQ
