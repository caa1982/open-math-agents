import OMAStatements.S_mo_382934
import Mathlib

open OMA.S_mo_382934

theorem OMA.solution : type_of% @OMA.S_mo_382934.main := by
  intro z a b hz h
  obtain ⟨h0a, h0b⟩ := h 0
  obtain ⟨h1a, h1b⟩ := h 1
  simp only [Int.cast_zero, Int.cast_one] at h0a h0b h1a h1b
  have hzb : star z ≠ 0 := by simpa using hz
  have e1 : star z * b = 0 := by linear_combination h0a - h1a
  have e2 : z * a = 0 := by linear_combination h1b - h0b
  exact ⟨(mul_eq_zero.mp e2).resolve_left hz, (mul_eq_zero.mp e1).resolve_left hzb⟩
