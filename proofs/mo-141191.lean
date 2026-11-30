import OMAStatements.S_mo_141191
import Mathlib

open OMA.S_mo_141191

theorem OMA.solution : type_of% @OMA.S_mo_141191.main := by
  rw [Real.sqrt_lt' (by norm_num), one_pow, div_lt_one Real.pi_pos]
  linarith [Real.pi_gt_three]
