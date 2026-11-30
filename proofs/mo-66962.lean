import OMAStatements.S_mo_66962
import Mathlib

open OMA.S_mo_66962

open Polynomial

namespace HV18q

noncomputable def E {m : ℕ} (a : Fin m → ℂ) (k : ℕ) : ℂ :=
  ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)), ∏ i ∈ s, a i

lemma E_zero {m : ℕ} (a : Fin m → ℂ) : E a 0 = 1 := by
  simp [E]

lemma coeffP {m : ℕ} (a : Fin m → ℂ) (j : ℕ) (hj : j ≤ m) :
    (∏ k : Fin m, (X - C (a k))).coeff j = (-1) ^ (m - j) * E a (m - j) := by
  have e : (∏ k : Fin m, (X - C (a k))) = ∏ k ∈ Finset.univ, (X + C (-a k)) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_neg, sub_eq_add_neg]
  rw [e, Finset.prod_X_add_C_coeff _ _ (by simpa using hj)]
  simp only [Finset.card_univ, Fintype.card_fin, E, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.prod_neg, (Finset.mem_powersetCard.1 hs).2]

lemma coeffP0 {m : ℕ} (a : Fin m → ℂ) (j : ℕ) (hj : m < j) :
    (∏ k : Fin m, (X - C (a k))).coeff j = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C (a k))]
  simpa using hj

end HV18q

open HV18q in
theorem OMA.solution : type_of% @OMA.S_mo_66962.main := by
  intro n hn a b
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hsgn : ∀ k : ℕ, ((-1 : ℂ) ^ k) ≠ 0 := fun k => pow_ne_zero k (by norm_num)
  change _ ↔ ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 → E b k = ((n : ℂ) - (k : ℂ)) / (n : ℂ) * E a k
  constructor
  · intro h k hk1 hk2
    have hc := congrArg (fun p => Polynomial.coeff p (n - 1 - k)) h
    simp only [coeff_derivative, coeff_C_mul] at hc
    rw [coeffP a _ (by omega), coeffP b _ (by omega)] at hc
    have e1 : n - (n - 1 - k + 1) = k := by omega
    have e2 : n - 1 - (n - 1 - k) = k := by omega
    have e3 : ((n - 1 - k : ℕ) : ℂ) + 1 = (n : ℂ) - k := by
      have : n - 1 - k + 1 + k = n := by omega
      have h' : ((n - 1 - k : ℕ) : ℂ) + 1 + k = n := by exact_mod_cast this
      linear_combination h'
    rw [e1, e2, e3] at hc
    field_simp
    have := mul_left_cancel₀ (hsgn k) (show (-1) ^ k * (E a k * (n - k)) = (-1) ^ k * (n * E b k)
      by linear_combination hc)
    linear_combination -this
  · intro h
    ext j
    simp only [coeff_derivative, coeff_C_mul]
    by_cases hj : j ≤ n - 1
    · rw [coeffP a _ (by omega), coeffP b _ hj]
      have e1 : n - (j + 1) = n - 1 - j := by omega
      rw [e1]
      set k := n - 1 - j with hk
      have e3 : (j : ℂ) + 1 = (n : ℂ) - k := by
        have : j + 1 + k = n := by omega
        have h' : (j : ℂ) + 1 + k = n := by exact_mod_cast this
        linear_combination h'
      rw [e3]
      by_cases hk0 : k = 0
      · rw [hk0, E_zero, E_zero]; simp
      · rw [h k (by omega) (by omega)]
        field_simp
    · push Not at hj
      rw [coeffP0 a _ (by omega), coeffP0 b _ (by omega)]
      simp
