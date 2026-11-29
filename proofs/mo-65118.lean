import OMAStatements.S_mo_65118
import Mathlib

open OMA.S_mo_65118

theorem OMA.solution : type_of% @OMA.S_mo_65118.main := by
  intro V _ _ G _ n u v
  constructor
  · rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, SimpleGraph.card_set_walk_length_eq]
    simp only [simplePathCount, repeatedWalkCount, Nat.cast_id]
    exact (Finset.card_filter_add_card_filter_not _).symm
  · simp only [simplePathCount]
    exact (Fintype.card_ofFinset _ (fun x => by
      simp [SimpleGraph.mem_finsetWalkLength_iff, and_comm]; exact Iff.rfl)).symm
