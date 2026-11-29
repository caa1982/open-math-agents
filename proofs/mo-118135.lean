import OMAStatements.S_mo_118135
import Mathlib

open OMA.S_mo_118135
open Finset

lemma hv15_ie {α : Type*} [Fintype α] [DecidableEq α] (𝓕 : Finset (Finset α)) (B : Finset α)
    (m : ℕ) :
    ∑ C ∈ (univ \ B).powerset, (-1 : ℤ) ^ C.card *
      ((({F ∈ 𝓕 | Disjoint F (B ∪ C)}).card.choose m : ℕ) : ℤ)
    = (({H ∈ powersetCard m {F ∈ 𝓕 | Disjoint F B} | univ \ B ⊆ H.biUnion id}).card : ℤ) := by
  have step1 : ∀ C : Finset α, ((({F ∈ 𝓕 | Disjoint F (B ∪ C)}).card.choose m : ℕ) : ℤ)
      = ∑ H ∈ powersetCard m {F ∈ 𝓕 | Disjoint F B},
          if Disjoint (H.biUnion id) C then (1 : ℤ) else 0 := by
    intro C
    rw [← card_powersetCard, Finset.sum_boole]
    congr 2
    ext H
    simp only [mem_powersetCard, mem_filter, subset_iff, disjoint_biUnion_left, id]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun F hF => ⟨(h1 hF).1, (disjoint_union_right.mp (h1 hF).2).1⟩, h2⟩,
        fun F hF => (disjoint_union_right.mp (h1 hF).2).2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun F hF => ⟨(h1 hF).1, disjoint_union_right.mpr ⟨(h1 hF).2, h3 F hF⟩⟩, h2⟩
  simp_rw [step1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have step3 : ∀ H : Finset (Finset α),
      ∑ C ∈ (univ \ B).powerset, (-1 : ℤ) ^ C.card *
        (if Disjoint (H.biUnion id) C then (1 : ℤ) else 0)
      = if univ \ B ⊆ H.biUnion id then 1 else 0 := by
    intro H
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have hf : {C ∈ (univ \ B).powerset | Disjoint (H.biUnion id) C}
        = ((univ \ B) \ H.biUnion id).powerset := by
      ext C
      simp only [mem_filter, mem_powerset, subset_sdiff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
    rw [hf, Finset.sum_powerset_neg_one_pow_card]
    simp only [sdiff_eq_empty_iff_subset]
  simp_rw [step3]
  rw [Finset.sum_boole]

theorem OMA.solution : type_of% @OMA.S_mo_118135.main := by
  classical
  intro n d k m hd hk
  have hEC : ∀ B : Finset (V n), exactCount n d m B
      = (({H ∈ powersetCard m {F ∈ flats n d | Disjoint F B} | univ \ B ⊆ H.biUnion id}).card : ℤ) := by
    intro B
    unfold exactCount avoid
    convert hv15_ie (flats n d) B m
  constructor
  · rintro ⟨H, hH, hm, hk'⟩
    refine ⟨univ \ H.biUnion id, hk', ?_⟩
    rw [hEC]
    have hmem : H ∈ {H' ∈ powersetCard m {F ∈ flats n d | Disjoint F (univ \ H.biUnion id)} |
        univ \ (univ \ H.biUnion id) ⊆ H'.biUnion id} := by
      simp only [mem_filter, mem_powersetCard]
      refine ⟨⟨fun F hF => mem_filter.mpr ⟨hH hF, ?_⟩, hm⟩, ?_⟩
      · exact Finset.disjoint_sdiff.mono_left (subset_biUnion_of_mem id hF)
      · intro x hx
        simp only [mem_sdiff, mem_univ, true_and, not_not] at hx
        exact hx
    exact_mod_cast card_pos.mpr ⟨H, hmem⟩
  · rintro ⟨B, hB, hpos⟩
    rw [hEC] at hpos
    obtain ⟨H, hH⟩ := card_pos.mp (by exact_mod_cast hpos)
    simp only [mem_filter, mem_powersetCard] at hH
    obtain ⟨⟨hsub, hm⟩, hcov⟩ := hH
    refine ⟨H, fun F hF => (mem_filter.mp (hsub hF)).1, hm, ?_⟩
    have : univ \ H.biUnion id = B := by
      ext x
      simp only [mem_sdiff, mem_univ, true_and]
      constructor
      · intro hx
        by_contra hxB
        exact hx (hcov (by simp [hxB]))
      · intro hxB hx
        obtain ⟨F, hF, hxF⟩ := mem_biUnion.mp hx
        exact disjoint_left.mp (mem_filter.mp (hsub hF)).2 hxF hxB
    rw [this, hB]
