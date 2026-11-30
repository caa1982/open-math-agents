import OMAStatements.S_mo_240464
import Mathlib

open OMA.S_mo_240464

theorem OMA.solution : type_of% @OMA.S_mo_240464.main := by
  intro a b c d e f g h h1 h2
  by_contra hc
  push Not at hc
  obtain ⟨p, q⟩ := hc
  have ha : a = 0 := by
    have : a * (e * h - f * g) = 0 := by linear_combination e * q - f * p
    exact (mul_eq_zero.1 this).resolve_right h2
  have hc' : c = 0 := by
    have : c * (e * h - f * g) = 0 := by linear_combination (-h) * p + g * q
    exact (mul_eq_zero.1 this).resolve_right h2
  apply h1
  rw [ha, hc']
  ring
