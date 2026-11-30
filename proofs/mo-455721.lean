import OMAStatements.S_mo_455721
import Mathlib

open OMA.S_mo_455721

theorem OMA.solution : type_of% @OMA.S_mo_455721.main := by
  have hb : ballOne = {(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1)} := by
    simp only [ballOne, generators, inverse, Finset.image_insert, Finset.image_singleton]
    norm_num
    decide
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    simp only [generators, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> norm_num [mul, inverse]
  · rw [hb]; decide
  · rw [hb]; decide
