import OMAStatements.S_mo_39156
import Mathlib

open OMA.S_mo_39156

theorem OMA.solution : type_of% @OMA.S_mo_39156.main := by
  intro n k l F hk hi
  have hd : (F : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.powersetCard l) := by
    intro A hA B hB hAB
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSA hSB
    rw [Finset.mem_powersetCard] at hSA hSB
    have h1 := hi A hA B hB hAB
    have h2 := Finset.card_le_card (Finset.subset_inter hSA.1 hSB.1)
    omega
  have h1 := Finset.card_biUnion hd
  have h2 : F.biUnion (fun A => A.powersetCard l) ⊆
      (Finset.univ : Finset (Fin n)).powersetCard l := by
    intro S hS
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard] at hS ⊢
    obtain ⟨A, _, _, h'⟩ := hS
    exact ⟨Finset.subset_univ _, h'⟩
  have h3 := Finset.card_le_card h2
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, h1,
    Finset.sum_congr rfl (fun A hA => by rw [Finset.card_powersetCard, hk A hA])] at h3
  simpa [Finset.sum_const, smul_eq_mul] using h3
