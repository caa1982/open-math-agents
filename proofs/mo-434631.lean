import OMAStatements.S_mo_434631
import Mathlib

open OMA.S_mo_434631
open Polynomial

theorem hv_encode_cont (n : ℕ) : Continuous (encode n) := by
  apply continuous_pi
  intro k
  have hc : ∀ i : ℕ, Continuous (fun v : Fin (n + 1) → ℝ => (ofFn (n + 1) v).coeff i) := by
    intro i
    exact ((Polynomial.lcoeff ℝ i).comp (ofFn (R := ℝ) (n + 1))).continuous_of_finiteDimensional
  unfold encode
  simp only [pow_two, coeff_mul]
  exact continuous_finset_sum _ fun x _ => (hc x.1).mul (hc x.2)

theorem hv_deg (n : ℕ) (v : Fin (n + 1) → ℝ) : ((ofFn (n + 1) v) ^ 2).natDegree ≤ 2 * n := by
  have h1 : (ofFn (n + 1) v).natDegree < n + 1 := ofFn_natDegree_lt (by omega) v
  calc ((ofFn (n + 1) v) ^ 2).natDegree ≤ 2 * (ofFn (n + 1) v).natDegree := natDegree_pow_le
    _ ≤ 2 * n := by omega

theorem hv_encode_eq (n : ℕ) (v w : Fin (n + 1) → ℝ) :
    encode n v = encode n w ↔ v = w ∨ v = -w := by
  constructor
  · intro h
    have hsq : (ofFn (n + 1) v) ^ 2 = (ofFn (n + 1) w) ^ 2 := by
      ext k
      by_cases hk : k < 2 * n + 1
      · exact congrFun h ⟨k, hk⟩
      · rw [coeff_eq_zero_of_natDegree_lt (by have := hv_deg n v; omega),
          coeff_eq_zero_of_natDegree_lt (by have := hv_deg n w; omega)]
    have hm : (ofFn (n + 1) v - ofFn (n + 1) w) * (ofFn (n + 1) v + ofFn (n + 1) w) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.1 hm with h1 | h1
    · left
      exact injective_ofFn (n + 1) (sub_eq_zero.1 h1)
    · right
      apply injective_ofFn (R := ℝ) (n + 1)
      rw [map_neg]
      linear_combination h1
  · rintro (rfl | rfl)
    · rfl
    · funext k
      simp [encode, map_neg]

theorem OMA.solution : type_of% @OMA.S_mo_434631.main := by
  intro n
  refine ⟨hv_encode_cont n, hv_encode_eq n, ?_⟩
  let f : RealProjective n → (Fin (2 * n + 1) → ℝ) :=
    Quotient.lift (fun v : unitSphere n => encode n v.val) (by
      intro a b h
      rcases h with h | h
      · simp only [h]
      · simp only [h]
        exact (hv_encode_eq n _ _).2 (Or.inr rfl))
  have hcs : IsCompact (unitSphere n) := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_eq (continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2)
        continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun v hv => ?_⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have h1 : v i ^ 2 ≤ 1 := by
        have hv' : ∑ i, v i ^ 2 = 1 := hv
        rw [← hv']
        exact Finset.single_le_sum (f := fun i => v i ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)
      rw [Real.norm_eq_abs]
      exact (sq_le_one_iff_abs_le_one _).1 h1
  have : CompactSpace (unitSphere n) := isCompact_iff_compactSpace.1 hcs
  have hfc : Continuous f :=
    ((hv_encode_cont n).comp continuous_subtype_val).quotient_lift _
  have hfi : Function.Injective f := by
    intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    intro h
    apply Quotient.sound
    exact (hv_encode_eq n _ _).1 h
  exact ⟨f, (hfc.isClosedEmbedding hfi).isEmbedding, fun v => rfl⟩
