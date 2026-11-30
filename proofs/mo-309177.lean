import OMAStatements.S_mo_309177
import Mathlib

open OMA.S_mo_309177

theorem OMA.solution : type_of% @OMA.S_mo_309177.main := by
  intro x
  split_ifs with h
  · ext z
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    nlinarith [sq_nonneg z]
  · ext z
    simp only [Set.mem_setOf_eq, Set.mem_Icc]
    have hx : 0 ≤ x + 1 := by linarith
    rw [← abs_le]
    constructor
    · intro hz
      exact Real.abs_le_sqrt (by linarith)
    · intro hz
      have h1 : |z| ^ 2 ≤ Real.sqrt (x + 1) ^ 2 := pow_le_pow_left₀ (abs_nonneg z) hz 2
      rw [sq_abs, Real.sq_sqrt hx] at h1
      linarith
