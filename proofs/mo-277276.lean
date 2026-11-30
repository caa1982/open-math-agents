import OMAStatements.S_mo_277276
import Mathlib

open OMA.S_mo_277276

open Finset

namespace HV18u

variable {l r : ℕ} (N : Fin l → Finset (Fin r))

lemma excl_sub (S : Finset (Fin l)) {v : Fin l} (hv : v ∈ S) : exclusive N S v ⊆ hood N S := by
  intro y hy
  unfold exclusive at hy
  unfold hood
  exact mem_biUnion.2 ⟨v, hv, (mem_filter.1 hy).1⟩

lemma hood_erase (S : Finset (Fin l)) {v : Fin l} (hv : v ∈ S) :
    hood N (S.erase v) = hood N S \ exclusive N S v := by
  ext y
  unfold hood exclusive
  simp only [mem_biUnion, mem_erase, mem_sdiff, mem_filter, not_and, not_forall, not_not]
  constructor
  · rintro ⟨w, ⟨hwv, hwS⟩, hy⟩
    exact ⟨⟨w, hwS, hy⟩, fun _ => ⟨w, hwS, hwv, hy⟩⟩
  · rintro ⟨⟨w, hwS, hy⟩, h⟩
    by_cases hw : w = v
    · subst hw
      obtain ⟨w', hw'S, hw'v, hy'⟩ := h hy
      exact ⟨w', ⟨hw'v, hw'S⟩, hy'⟩
    · exact ⟨w, ⟨hw, hwS⟩, hy⟩

lemma key (S : Finset (Fin l)) {v : Fin l} (hv : v ∈ S) (u : Fin l) :
    (hood N ((insert u S).erase v)).card = (hood N S).card ↔
      (added N v u \ hood N S).card = (exclusive N S v \ added N v u).card := by
  have hsub := excl_sub N S hv
  have c1 := card_sdiff_add_card_eq_card hsub
  by_cases huv : u = v
  · subst huv
    rw [erase_insert_eq_erase, hood_erase N S hv]
    unfold added
    simp only [if_true, empty_sdiff, card_empty, sdiff_empty]
    omega
  · rw [erase_insert_of_ne huv]
    unfold added
    rw [if_neg huv]
    have hins : hood N (insert u (S.erase v)) = N u ∪ hood N (S.erase v) := by
      unfold hood; exact biUnion_insert
    rw [hins, hood_erase N S hv]
    set H := hood N S
    set X := exclusive N S v
    have c2 := card_sdiff_add_card (s := N u) (t := H \ X)
    have e3 : N u \ (H \ X) = (N u \ H) ∪ (N u ∩ X) := by
      ext y; simp only [mem_sdiff, mem_union, mem_inter]
      constructor
      · rintro ⟨h1, h2⟩; by_cases hyH : y ∈ H
        · exact Or.inr ⟨h1, by by_contra hX; exact h2 ⟨hyH, hX⟩⟩
        · exact Or.inl ⟨h1, hyH⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, fun h => h2 h.1⟩
        · exact ⟨h1, fun h => h.2 h2⟩
    have d3 : Disjoint (N u \ H) (N u ∩ X) := by
      rw [disjoint_left]; intro y h1 h2
      exact (mem_sdiff.1 h1).2 (hsub (mem_inter.1 h2).2)
    have c3 := card_union_of_disjoint d3
    rw [← e3] at c3
    have c4 := card_sdiff_add_card_inter X (N u)
    rw [inter_comm X (N u)] at c4
    omega

lemma part1 (S U : Finset (Fin l)) :
    (moves N S U).card = ∑ v ∈ S, ((boundary N S ∩ U).filter fun u =>
        (added N v u \ hood N S).card = (exclusive N S v \ added N v u).card).card := by
  unfold moves
  rw [card_filter, sum_product]
  refine sum_congr rfl fun v hv => ?_
  rw [card_filter]
  refine sum_congr rfl fun u _ => ?_
  exact if_congr (key N S hv u) rfl rfl

lemma part2 (dl dr : ℕ) (S : Finset (Fin l)) (h : regular N dl dr) :
    S.card * dl ≤ (hood N S).card * dr := by
  classical
  refine card_mul_le_card_mul (fun v y => y ∈ N v) (fun v hv => ?_) (fun y _ => ?_)
  · have e : (hood N S).bipartiteAbove (fun v y => y ∈ N v) v = N v := by
      ext y; unfold bipartiteAbove
      simp only [mem_filter, and_iff_right_iff_imp]
      intro hy; unfold hood; exact mem_biUnion.2 ⟨v, hv, hy⟩
    rw [e, h.1 v]
  · rw [← h.2 y]
    unfold bipartiteBelow
    exact card_le_card (filter_subset_filter _ (subset_univ S))

def N0 : Fin 10 → Finset (Fin 5) :=
  ![{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}]

end HV18u

open HV18u in
theorem OMA.solution : type_of% @OMA.S_mo_277276.main := by
  refine ⟨fun l r N S U => part1 N S U, fun l r dl dr N S h => part2 N dl dr S h, ?_⟩
  refine ⟨N0, {0, 1, 2}, {0, 1, 5}, {0, 1, 4}, ?_⟩
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩
