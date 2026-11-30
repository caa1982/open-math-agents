import OMAStatements.S_arxiv_2006_10209
import Mathlib

open OMA.S_arxiv_2006_10209

namespace OMA.S14C

theorem altA {R : Type} [CommRing R] (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Finset.range (n + 1), ((n.choose m : ℕ) : R) * (-1) ^ (n - m) = 0 := by
  have h := add_pow (1 : R) (-1) n
  rw [add_neg_cancel, zero_pow (by omega)] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem altB {R : Type} [CommRing R] (n : ℕ) (hn : 2 ≤ n) :
    ∑ m ∈ Finset.range (n + 1), ((n.choose m : ℕ) : R) * (-1) ^ (n - m) * (m : R) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, add_zero]
  have : ∀ m ∈ Finset.range (k + 1),
      (((k + 1).choose (m + 1) : ℕ) : R) * (-1) ^ (k + 1 - (m + 1)) * ((m + 1 : ℕ) : R) =
        ((k + 1 : ℕ) : R) * ((((k.choose m : ℕ) : R)) * (-1) ^ (k - m)) := by
    intro m _
    have e := Nat.add_one_mul_choose_eq k m
    have e2 : ((k + 1 : ℕ) : R) * ((k.choose m : ℕ) : R) =
        (((k + 1).choose (m + 1) : ℕ) : R) * ((m + 1 : ℕ) : R) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, e]
    rw [show k + 1 - (m + 1) = k - m by omega]
    linear_combination (-1 : R) ^ (k - m) * e2.symm
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, altA k (by omega), mul_zero]

theorem perJ {R : Type} [CommRing R] {c : ℕ} (J : Finset (Fin c)) (hJ : 2 ≤ J.card)
    (xJ G H : R) :
    ∑ I ∈ J.powerset.filter (fun I => I.Nonempty),
      (-1 : R) ^ (J.card - I.card) * xJ * (G - (I.card : R) * H) =
      -((-1 : R) ^ J.card * xJ * G) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not J.powerset (fun I => I.Nonempty)
    (fun I => (-1 : R) ^ (J.card - I.card) * xJ * (G - (I.card : R) * H))
  have hnot : J.powerset.filter (fun I => ¬ I.Nonempty) = {∅} := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · intro h; subst h; exact ⟨Finset.empty_subset _, rfl⟩
  rw [hnot, Finset.sum_singleton, Finset.sum_powerset_apply_card
    (f := fun m => (-1 : R) ^ (J.card - m) * xJ * (G - (m : R) * H))] at hsplit
  have hA := altA (R := R) J.card (by omega)
  have hB := altB (R := R) J.card hJ
  have hfull : ∑ m ∈ Finset.range (J.card + 1),
      (J.card.choose m) • ((-1 : R) ^ (J.card - m) * xJ * (G - (m : R) * H)) =
      xJ * G * (∑ m ∈ Finset.range (J.card + 1), ((J.card.choose m : ℕ) : R) * (-1) ^ (J.card - m))
      - xJ * H * (∑ m ∈ Finset.range (J.card + 1),
          ((J.card.choose m : ℕ) : R) * (-1) ^ (J.card - m) * (m : R)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [nsmul_eq_mul]
    ring
  rw [hfull, hA, hB] at hsplit
  simp only [Finset.card_empty, Nat.cast_zero, Nat.sub_zero, zero_mul, sub_zero,
    mul_zero] at hsplit
  linear_combination hsplit

end OMA.S14C

open OMA.S14C in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10209.main := by
  intro R _ c i x g h
  set G := ∑ k ∈ Finset.range (i + 1), g k
  have hG : ∀ I : Finset (Fin c), ∑ k ∈ Finset.range (i + 1), (g k - (I.card : R) * h k) =
      G - (I.card : R) * ∑ k ∈ Finset.range (i + 1), h k := by
    intro I
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  simp_rw [hG]
  rw [Finset.sum_comm' (t' := (Finset.univ : Finset (Finset (Fin c))).filter (fun J => 2 ≤ J.card))
    (s' := fun J => J.powerset.filter (fun I => I.Nonempty))]
  · rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro J hJ
    rw [Finset.mem_filter] at hJ
    rw [perJ J hJ.2]
  · intro I J
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
    tauto
