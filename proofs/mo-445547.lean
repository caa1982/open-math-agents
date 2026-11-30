import OMAStatements.S_mo_445547
import Mathlib

open OMA.S_mo_445547

theorem OMA.solution : type_of% @OMA.S_mo_445547.main := by
  intro n t ht
  have h := Matrix.det_vandermonde_ne_zero_iff.2 ht
  exact (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.vandermonde t)).2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
