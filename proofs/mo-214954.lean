import OMAStatements.S_mo_214954
import Mathlib

open OMA.S_mo_214954

/- Proof. Elements of order d are grouped by the cyclic subgroup they generate; each cyclic
subgroup of order d has exactly totient d generators, so totient d divides the number of
elements of order d, and x d is the quotient (the number of cyclic subgroups of order d).
Every element order divides the group order, so summing over divisors counts all elements. -/

open Finset in
lemma hv_dvd {G : Type} [Group G] [Fintype G] [DecidableEq G] (d : ℕ) :
    d.totient ∣ (univ.filter fun g : G => orderOf g = d).card := by
  classical
  set s := univ.filter fun g : G => orderOf g = d with hs
  rw [card_eq_sum_card_image (fun g => Subgroup.zpowers g) s]
  apply Finset.dvd_sum
  intro H hH
  obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hH
  have hg₀d : orderOf g₀ = d := (Finset.mem_filter.mp hg₀).2
  have hcardH : Fintype.card (Subgroup.zpowers g₀) = d := by rw [Fintype.card_zpowers, hg₀d]
  have key : (s.filter fun g => Subgroup.zpowers g = Subgroup.zpowers g₀).card =
      (univ.filter fun a : Subgroup.zpowers g₀ => orderOf a = d).card := by
    apply Finset.card_bij (fun g hg => (⟨g, by
      rw [← (Finset.mem_filter.mp hg).2]; exact Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g₀))
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs] at hg ⊢
      rw [Subgroup.orderOf_mk]
      exact hg.1
    · intro a ha b hb hab
      exact congrArg Subtype.val hab
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have hoa : orderOf (a : G) = d := by rw [Subgroup.orderOf_coe]; exact ha
      refine ⟨a, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs]
      refine ⟨hoa, ?_⟩
      apply Subgroup.eq_of_le_of_card_ge
      · exact (Subgroup.zpowers_le).mpr a.2
      · rw [Nat.card_zpowers, Nat.card_zpowers, hoa, hg₀d]
  rw [key, IsCyclic.card_orderOf_eq_totient (by rw [hcardH])]

theorem OMA.solution : type_of% @OMA.S_mo_214954.main := by
  intro G _ _
  classical
  haveI := Fintype.ofFinite G
  have hc : ∀ d, d.totient ∣ Nat.card {g : G // orderOf g = d} := by
    intro d
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact hv_dvd d
  refine ⟨fun d => Nat.card {g : G // orderOf g = d} / d.totient, ?_, ?_⟩
  · intro d _
    exact Nat.div_mul_cancel (hc d)
  · rw [Finset.sum_congr rfl (fun d _ => Nat.div_mul_cancel (hc d))]
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← Finset.card_eq_sum_card_fiberwise (f := orderOf) (s := Finset.univ)]
    · simp
    · intro g _
      exact Nat.mem_divisors.mpr ⟨orderOf_dvd_card, Fintype.card_ne_zero⟩
