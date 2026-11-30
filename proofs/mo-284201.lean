import OMAStatements.S_mo_284201
import Mathlib

open OMA.S_mo_284201

theorem OMA.solution : type_of% @OMA.S_mo_284201.main := by
  intro n p q r t ht
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right,
    norm_smul, Real.norm_of_nonneg ht]
