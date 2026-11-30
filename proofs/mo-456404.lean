import OMAStatements.S_mo_456404
import Mathlib

open OMA.S_mo_456404

theorem OMA.solution : type_of% @OMA.S_mo_456404.main := by
  intro k x y
  obtain ⟨a, b, u⟩ := x
  obtain ⟨c, d, w⟩ := y
  refine ⟨?_, ?_, ?_⟩
  · simp only [pairing, reflect]; ring
  · simp [reflect]
  · intro v
    simp only [v, pairing, reflect, mul_zero, Finset.sum_const_zero]
    refine ⟨by norm_num, by ring, by ring⟩
