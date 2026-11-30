import OMAStatements.S_mo_419943
import Mathlib

open OMA.S_mo_419943

theorem OMA.solution : type_of% @OMA.S_mo_419943.main := by
  intro n hn
  rw [Nat.totient, omegaSet]
  have h : (Finset.range n).filter n.Coprime =
      insert 1 ((Finset.range n).filter fun a => n.Coprime a ∧ a ≠ 1) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases ha : a = 1
      · exact Or.inl ha
      · exact Or.inr ⟨h1, h2, ha⟩
    · rintro (rfl | ⟨h1, h2, _⟩)
      · exact ⟨by omega, Nat.coprime_one_right n⟩
      · exact ⟨h1, h2⟩
  rw [h, Finset.card_insert_of_notMem (by simp)]
