import OMAStatements.S_mo_328337
import Mathlib

open OMA.S_mo_328337

theorem OMA.solution : type_of% @OMA.S_mo_328337.main := by
  intro R _ σ a x y; simp only [D, map_add, map_mul, map_one]; refine ⟨?_, ?_, ?_⟩ <;> noncomm_ring
