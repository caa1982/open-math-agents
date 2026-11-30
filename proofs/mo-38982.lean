import OMAStatements.S_mo_38982
import Mathlib

open OMA.S_mo_38982

theorem OMA.solution : type_of% @OMA.S_mo_38982.main := by
  intro a b c hab hbc
  ext x
  simp only [Set.mem_diff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    push_neg at h3
    by_contra hx
    rcases lt_or_gt_of_ne hx with h | h
    · exact absurd (h3.1 h1) (not_le.2 h)
    · exact absurd (h3.2 h) (not_le.2 h2)
  · rintro rfl
    exact ⟨⟨hab, hbc⟩, by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact lt_irrefl _ h⟩
