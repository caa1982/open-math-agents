import OMAStatements.S_mo_339155
import Mathlib

open OMA.S_mo_339155
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_339155.main := by
  intro n A w b hw hb v hv
  apply hb
  rw [← hv, Matrix.dotProduct_mulVec, hw]
  simp
