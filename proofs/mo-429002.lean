import OMAStatements.S_mo_429002
import Mathlib

open OMA.S_mo_429002

theorem hv_c2 (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_429002.main := by
  intro n k E hE hk hEk
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨X, hX, hXE⟩
    refine ⟨X, Finset.subset_univ _, E \ X.powersetCard 2, Finset.sdiff_subset, ?_, ?_, ?_⟩
    · intro x _ e he hxe
      by_cases hx : x ∈ X
      · exact Or.inl hx
      · right
        rw [Finset.mem_sdiff]
        refine ⟨he, fun h => hx ?_⟩
        exact (Finset.mem_powersetCard.1 h).1 hxe
    · simp [hX]
    · have h1 := Finset.card_sdiff_add_card_eq_card hXE
      rw [Finset.card_powersetCard, hX] at h1
      omega
  · rintro ⟨X, -, Y, hY, hcov, hcost, hsize⟩
    simp only [Finset.sum_const, smul_eq_mul, mul_one, mul_zero, Finset.sum_const_zero,
      add_zero] at hcost
    set ins := E.filter (fun e => e ⊆ X) with hins
    have hinsP : ins ⊆ X.powersetCard 2 := by
      intro e he
      rw [hins, Finset.mem_filter] at he
      exact Finset.mem_powersetCard.2 ⟨he.2, hE e he.1⟩
    have ht : ins.card ≤ X.card.choose 2 := by
      have := Finset.card_le_card hinsP
      rwa [Finset.card_powersetCard] at this
    have hEY : E ⊆ Y ∪ ins := by
      intro e he
      by_cases hy : e ∈ Y
      · exact Finset.mem_union_left _ hy
      · apply Finset.mem_union_right
        rw [hins, Finset.mem_filter]
        refine ⟨he, fun x hx => ?_⟩
        rcases hcov x (Finset.mem_univ x) e he hx with h | h
        · exact h
        · exact absurd h hy
    have hcard : E.card ≤ Y.card + ins.card :=
      le_trans (Finset.card_le_card hEY) (Finset.card_union_le _ _)
    have hkey : k.choose 2 + X.card ≤ k + ins.card := by omega
    have hmk : X.card = k := by
      by_contra hne
      have hlt : X.card < k := lt_of_le_of_ne hcost hne
      have a1 := hv_c2 k
      have a2 := hv_c2 X.card
      have hkey' : k.choose 2 + X.card ≤ k + X.card.choose 2 := le_trans hkey (by omega)
      zify at a1 a2 hkey' hlt hk
      nlinarith [mul_pos (show (0 : ℤ) < (k : ℤ) - X.card by omega)
        (show (0 : ℤ) < (k : ℤ) + X.card - 3 by omega)]
    refine ⟨X, hmk, ?_⟩
    have heq : ins = X.powersetCard 2 := by
      apply Finset.eq_of_subset_of_card_le hinsP
      rw [Finset.card_powersetCard, hmk]
      rw [hmk] at hkey
      omega
    rw [← heq]
    exact Finset.filter_subset _ _
  · rw [Finset.sum_congr rfl hE, Finset.sum_const, smul_eq_mul, mul_comm]
