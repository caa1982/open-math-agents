import OMAStatements.S_mo_228385
import Mathlib

open OMA.S_mo_228385
open Finset

namespace HV27K

lemma sum_split {m n : ℕ} (f : (Fin (n+1) → Fin m) → ℝ) :
    ∑ w, f w = ∑ x, ∑ w' : Fin n → Fin m, f (Fin.cons x w') := by
  rw [← (Fin.consEquiv fun _ => Fin m).sum_comp, Fintype.sum_prod_type]
  rfl

lemma visits_cons {m n : ℕ} (C : Fin m → Bool) (x : Fin m) (w' : Fin n → Fin m) :
    visits C (Fin.cons x w' : Fin (n+1) → Fin m) = (if C x then 1 else 0) + visits C w' := by
  unfold visits
  rw [Fin.sum_univ_succ]
  simp

lemma weight_cons {m n : ℕ} (P : Fin m → Fin m → ℝ) (p : Fin m → ℝ) (x : Fin m)
    (w' : Fin n → Fin m) :
    weight P (n+1) p (Fin.cons x w' : Fin (n+1) → Fin m) = p x * weight P n (P x) w' := by
  simp [weight]

lemma weight_nonneg {m : ℕ} (P : Fin m → Fin m → ℝ) (hP : ∀ x y, 0 ≤ P x y) :
    ∀ (n : ℕ) (p : Fin m → ℝ), (∀ x, 0 ≤ p x) → ∀ w, 0 ≤ weight P n p w
  | 0, _, _, _ => by simp [weight]
  | n+1, p, hp, w => by
      simp only [weight]
      exact mul_nonneg (hp _) (weight_nonneg P hP n _ (hP _) _)

lemma weight_sum {m : ℕ} (P : Fin m → Fin m → ℝ) (hP1 : ∀ x, ∑ y, P x y = 1) :
    ∀ (n : ℕ) (p : Fin m → ℝ), ∑ x, p x = 1 → ∑ w : Fin n → Fin m, weight P n p w = 1
  | 0, _, _ => by simp [weight]
  | n+1, p, hp => by
      rw [sum_split]
      simp_rw [weight_cons, ← Finset.mul_sum, weight_sum P hP1 n _ (hP1 _), mul_one]
      exact hp

lemma thr_eq {m : ℕ} (P : Fin m → Fin m → ℝ) (C : Fin m → Bool) :
    ∀ (n : ℕ) (p : Fin m → ℝ) (B : Fin n → Fin m → Bool) (r : ℕ),
      threshold P C n p B r = ∑ w : Fin n → Fin m,
        if (∀ s, B s (w s) = true) ∧ r ≤ visits C w then weight P n p w else 0
  | 0, p, B, r => by
      simp [threshold, weight, visits]
  | n+1, p, B, r => by
      rw [threshold, sum_split]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [thr_eq P C n (P x) (Fin.tail B)]
      by_cases hB : B 0 x = true
      · rw [if_pos hB, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [visits_cons, weight_cons]
        have e1 : (∀ s, B s ((Fin.cons x w' : Fin (n+1) → Fin m) s) = true) ↔
            ∀ s, Fin.tail B s (w' s) = true := by
          rw [Fin.forall_fin_succ]
          simp [hB, Fin.tail]
        have e2 : r - (if C x then 1 else 0) ≤ visits C w' ↔
            r ≤ (if C x then 1 else 0) + visits C w' := Nat.sub_le_iff_le_add'
        by_cases h1 : ∀ s, Fin.tail B s (w' s) = true
        · by_cases h2 : r ≤ (if C x then 1 else 0) + visits C w'
          · rw [if_pos ⟨h1, e2.2 h2⟩, if_pos ⟨e1.2 h1, h2⟩]
          · rw [if_neg (fun h => h2 (e2.1 h.2)), if_neg (fun h => h2 h.2), mul_zero]
        · rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 (e1.1 h.1)), mul_zero]
      · rw [if_neg hB]
        symm
        apply Finset.sum_eq_zero
        intro w' _
        rw [if_neg]
        intro h
        exact hB (by simpa using h.1 0)

lemma key {m n : ℕ} (w : Fin n → Fin m) (j : Fin n) (c : Fin m → Bool)
    (hc : ∀ x y, x ≤ y → c y = true → c x = true) :
    c (kth w j) = true ↔ j.val + 1 ≤ visits c w := by
  have hv : visits c w = (Finset.univ.filter (fun k => c (w (Tuple.sort w k)) = true)).card := by
    unfold visits
    rw [← Equiv.sum_comp (Tuple.sort w)]
    simp [Finset.sum_boole]
  rw [hv]
  have hmono := Tuple.monotone_sort w
  unfold kth
  constructor
  · intro h
    have hs : Finset.Iic j ⊆ Finset.univ.filter (fun k => c (w (Tuple.sort w k)) = true) := by
      intro k hk
      simp only [Finset.mem_Iic] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hc _ _ (hmono hk) h
    have := Finset.card_le_card hs
    simpa using this
  · intro h
    by_contra hn
    have hs : Finset.univ.filter (fun k => c (w (Tuple.sort w k)) = true) ⊆ Finset.Iio j := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_Iio]
      by_contra hjk
      exact hn (hc _ _ (hmono (not_lt.1 hjk)) hk)
    have := Finset.card_le_card hs
    simp at this
    omega

lemma rank_eq {m n : ℕ} (p : Fin m → ℝ) (P : Fin m → Fin m → ℝ) (B : Fin n → Fin m → Bool)
    (j : Fin n) (i : Fin m) :
    rankMass p P B j i = ∑ w : Fin n → Fin m,
      if (∀ s, B s (w s) = true) ∧ kth w j = i then weight P n p w else 0 := by
  unfold rankMass
  rw [thr_eq, thr_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h1 := key w j (fun x => decide (x ≤ i))
    (by intro x y hxy hy; simp only [decide_eq_true_eq] at hy ⊢; exact le_trans hxy hy)
  have h2 := key w j (fun x => decide (x < i))
    (by intro x y hxy hy; simp only [decide_eq_true_eq] at hy ⊢; exact lt_of_le_of_lt hxy hy)
  simp only [decide_eq_true_eq] at h1 h2
  simp only [← h1, ← h2]
  rcases lt_trichotomy (kth w j) i with h | h | h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [h.ne', not_le.2 h, not_lt.2 h.le]

end HV27K

open HV27K in
theorem OMA.solution : type_of% @OMA.S_mo_228385.main := by
  intro m n p P hp hp1 hP hP1 j t
  refine ⟨weight_nonneg P hP n p hp, weight_sum P hP1 n p hp1, ?_, ?_⟩
  · intro i
    rw [rank_eq]
    unfold pathProb
    simp
  · rw [Finset.sum_congr rfl fun i _ => rank_eq p P (atState t i) j i, Finset.sum_comm]
    unfold pathProb
    refine Finset.sum_congr rfl fun w _ => ?_
    have hiff : ∀ i, (∀ s, atState t i s (w s) = true) ↔ w t = i := by
      intro i
      constructor
      · intro h
        have := h t
        simpa [atState] using this
      · intro h s
        simp only [atState, decide_eq_true_eq]
        by_cases hs : s = t
        · right; rw [hs]; exact h
        · left; exact hs
    simp only [hiff]
    rw [Finset.sum_eq_single (w t)]
    · simp [eq_comm]
    · intro b _ hb
      rw [if_neg]
      rintro ⟨h1, _⟩
      exact hb h1.symm
    · simp
