import OMAStatements.S_mo_454742
import Mathlib

open OMA.S_mo_454742

theorem OMA.solution : type_of% @OMA.S_mo_454742.main := by
  intro a b c d x y hac h1 h2 h3 h4
  have e : (a - c) * (x - y) = 0 := by linear_combination h1 - h2 - h3 + h4
  have := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hac)
  exact sub_eq_zero.mp this
