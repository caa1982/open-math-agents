import OMAStatements.S_mo_318757
import Mathlib

open OMA.S_mo_318757

theorem OMA.solution : type_of% @OMA.S_mo_318757.main := by
  intro E _ _ J L q hq hL hJ v hv
  by_contra hc
  push_neg at hc
  have h1 : q v = 0 := le_antisymm (by linarith [hq (J v)]) (hq v)
  have h2 : q (J v) = 0 := le_antisymm (by linarith [hq v]) (hq (J v))
  exact hv (hJ v ((hL v).1 h1) ((hL _).1 h2))
