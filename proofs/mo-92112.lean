import OMAStatements.S_mo_92112
import Mathlib

open OMA.S_mo_92112

theorem OMA.solution : type_of% @OMA.S_mo_92112.main := by
  intro p hp x y s t hxy hst h
  haveI := Fact.mk hp
  subst hst
  have : s * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  have hs : s = 0 := (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hxy)
  exact ⟨hs, hs⟩
