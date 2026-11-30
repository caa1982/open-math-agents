import OMAStatements.S_mo_99379
import Mathlib

open OMA.S_mo_99379

theorem OMA.solution : type_of% @OMA.S_mo_99379.main := by
  intro l p n h
  rw [eq_div_iff (sub_ne_zero.2 h)]
  have := geom_sum₂_mul l p (n + 1)
  simpa using this
