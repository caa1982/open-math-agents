import OMAStatements.S_mo_256509
import Mathlib

open OMA.S_mo_256509

theorem OMA.solution : type_of% @OMA.S_mo_256509.main := by
  intro M N k r E _ A B hA hB hE
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · rw [← hB]; apply Finset.card_le_card; intro j hj; simp [hE i hi j hj]
  · rw [← hA]; apply Finset.card_le_card; intro i hi; simp [hE i hi j hj]
