import OMAStatements.S_mo_187801
import Mathlib

open OMA.S_mo_187801

theorem OMA.solution : type_of% @OMA.S_mo_187801.main := by
  refine ⟨by decide, by decide, ?_⟩
  intro p hp
  simp only [points, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by norm_num, by unfold onCurve; norm_num⟩
