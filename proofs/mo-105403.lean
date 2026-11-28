import OMAStatements.S_mo_105403
import Mathlib

open OMA.S_mo_105403
open Finset MvPolynomial

theorem PS {ι κ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [CommSemiring R]
    (g : ι → κ → R) : ∏ i, ∑ j, g i j = ∑ f : ι → κ, ∏ i, g i (f i) := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem mass_one (n : ℕ) (q : Fin n → ℕ) (P : Fin n → Fin n → ℝ) (hP1 : ∀ i, ∑ j, P i j = 1) :
    (∑ f : Active q → Fin n, routeMass q P f) = 1 := by
  unfold routeMass
  rw [← PS (fun (i : Active q) j => P i.val j)]
  simp [hP1]

theorem pgf_eq (n : ℕ) (q : Fin n → ℕ) (P : Fin n → Fin n → ℝ) :
    stepPGF q P = ∑ f : Active q → Fin n, monomial (routeNext q f) (routeMass q P f) := by
  unfold stepPGF
  rw [PS (fun (i : Active q) j => monomial (Finsupp.single j 1) (P i.val j)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← monomial_sum_prod, monomial_mul, one_mul]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_105403.main := by
  intro n q P hP0 hP1
  classical
  refine ⟨?_, mass_one n q P hP1, ?_⟩
  · intro s
    have hnn : 0 ≤ transition q P s := by
      unfold transition
      apply Finset.sum_nonneg
      intro f _
      exact Finset.prod_nonneg fun i _ => hP0 _ _
    refine ⟨?_, hnn⟩
    rw [pgf_eq, coeff_sum]
    unfold transition
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [coeff_monomial]
  · intro j
    unfold mean
    have hr : ∀ f : Active q → Fin n, ((routeNext q f) j : ℝ) =
        ((q j - 1 : ℕ) : ℝ) + ∑ i : Active q, (if f i = j then (1 : ℝ) else 0) := by
      intro f
      simp only [routeNext, remainder, Finsupp.coe_add, Pi.add_apply, Finsupp.onFinset_apply,
        Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
      push_cast
      rfl
    simp only [hr, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mass_one n q P hP1, mul_one,
      Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    -- ∑ f, [f i = j] * ∏ k, P k (f k) = P i j
    have : ∀ f : Active q → Fin n, (if f i = j then (1 : ℝ) else 0) * routeMass q P f =
        ∏ k : Active q, (if k = i then (if f k = j then P k.val (f k) else 0) else P k.val (f k)) := by
      intro f
      unfold routeMass
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      rw [if_pos rfl]
      have e : ∏ k ∈ Finset.univ.erase i, (if k = i then (if f k = j then P k.val (f k) else 0) else P k.val (f k)) =
          ∏ k ∈ Finset.univ.erase i, P k.val (f k) := by
        refine Finset.prod_congr rfl fun k hk => ?_
        rw [if_neg (Finset.ne_of_mem_erase hk)]
      rw [e]
      split_ifs <;> ring
    simp only [this]
    rw [← PS (fun (k : Active q) (j' : Fin n) =>
      if k = i then (if j' = j then P k.val j' else 0) else P k.val j')]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [if_true]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    have e : ∏ k ∈ Finset.univ.erase i, (∑ j' : Fin n, if k = i then (if j' = j then P k.val j' else 0) else P k.val j') = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      rw [Finset.sum_congr rfl fun j' _ => if_neg (Finset.ne_of_mem_erase hk)]
      exact hP1 _
    rw [e, mul_one]
