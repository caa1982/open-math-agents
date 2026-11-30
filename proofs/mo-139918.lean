import OMAStatements.S_mo_139918
import Mathlib

open OMA.S_mo_139918

theorem OMA.solution : type_of% @OMA.S_mo_139918.main := by
  classical
  intro X _ R S B hrefl hsymm hS hB hcard
  have hU : (S.biUnion (forbidden R)).card < Fintype.card X := by
    calc (S.biUnion (forbidden R)).card ≤ ∑ x ∈ S, (forbidden R x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ S, B := Finset.sum_le_sum hB
      _ = S.card * B := by rw [Finset.sum_const, smul_eq_mul]
      _ < Fintype.card X := hcard
  obtain ⟨z, -, hz⟩ : ∃ z ∈ (Finset.univ : Finset X), z ∉ S.biUnion (forbidden R) := by
    by_contra h
    push_neg at h
    have : (Finset.univ : Finset X) ⊆ S.biUnion (forbidden R) := fun z hz => h z hz
    have := Finset.card_le_card this
    rw [Finset.card_univ] at this
    omega
  have hzR : ∀ x ∈ S, ¬ R x z := by
    intro x hx hxz
    apply hz
    rw [Finset.mem_biUnion]
    exact ⟨x, hx, by simp [forbidden, hxz]⟩
  have hzS : z ∉ S := fun h => hzR z h (hrefl z)
  refine ⟨insert z S, Finset.subset_insert _ _, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact fun h => hzR y hy (hsymm _ _ h)
    · exact hzR x hx
    · exact hS x hx y hy hxy
  · rw [Finset.card_insert_of_notMem hzS]
    omega
