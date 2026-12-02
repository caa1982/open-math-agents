import OMAStatements.S_mo_65118

open OMA.S_mo_65118

theorem OMA.solution : type_of% @OMA.S_mo_65118.main := by
  intro V _ _ G _ n u v
  constructor
  · rw [G.adjMatrix_pow_apply_eq_card_walk, G.card_set_walk_length_eq]
    exact (Finset.card_filter_add_card_filter_not _).symm
  · symm
    exact Fintype.card_ofFinset _ fun w => by
      change w ∈ (G.finsetWalkLength n u v).filter _ ↔ w.IsPath ∧ w.length = n
      simp [G.mem_finsetWalkLength_iff, and_comm]
