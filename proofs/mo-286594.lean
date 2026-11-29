import OMAStatements.S_mo_286594
import Mathlib

open OMA.S_mo_286594

theorem OMA.solution : type_of% @OMA.S_mo_286594.main := by
  intro n s hs
  by_contra hne
  have disj : Disjoint s (s.image compl) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
    exact hne ⟨a, ha, aᶜ, hx, fun i => by simp⟩
  have h1 := Finset.card_union_of_disjoint disj
  rw [Finset.card_image_of_injective _ compl_injective] at h1
  have h2 : (s ∪ s.image compl).card ≤ 2 ^ n := by
    calc (s ∪ s.image compl).card ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
          Finset.card_le_univ _
      _ = 2 ^ n := by simp
  omega
