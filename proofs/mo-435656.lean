import OMAStatements.S_mo_435656
import Mathlib

open OMA.S_mo_435656

theorem OMA.solution : type_of% @OMA.S_mo_435656.main := by
  refine ⟨fun G _ ⟨c, hc⟩ => ?_, by simp⟩
  have hc1 : c = 1 := by rw [← hc 1 1, commutatorElement_one_left]
  rw [commutator_def, Subgroup.commutator_def, Subgroup.closure_eq_bot_iff]
  rintro g ⟨a, -, b, -, rfl⟩
  rw [Set.mem_singleton_iff, hc a b, hc1]
