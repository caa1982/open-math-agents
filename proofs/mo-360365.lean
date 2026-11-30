import OMAStatements.S_mo_360365
import Mathlib

open OMA.S_mo_360365

theorem OMA.solution : type_of% @OMA.S_mo_360365.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n S _ A w p h
    have hrow : ∀ i, ∑ s, w s * ∑ k, A s i k = ((n:ℝ) - 1) * p := by
      intro i
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [h i]
      have e : ∀ k, (if i = k then (0:ℝ) else p) = p - if i = k then p else 0 := fun k => by
        split_ifs <;> ring
      simp_rw [e]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.mem_univ, if_true]
      ring
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, laplace, Matrix.sub_apply,
      Matrix.diagonal_apply, smul_eq_mul, Matrix.one_apply, ones, mul_sub, Finset.sum_sub_distrib]
    rw [h i j]
    by_cases hij : i = j
    · subst hij
      simp only [if_true, mul_one]
      rw [hrow]
      ring
    · simp only [hij, if_false, mul_zero, Finset.sum_const_zero]
      ring
  · intro e t
    rcases e with ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;>
      refine ⟨by norm_num [middle, count], by norm_num [middle, largest, count], ?_⟩ <;>
      simp [Matrix.det_fin_three, laplace, adjThree, edge, middle, largest, count,
        Fin.sum_univ_three] <;> ring
  · intro p
    refine ⟨?_, ?_, ?_⟩
    · simp [Fintype.sum_prod_type, weight, middle, count]
      ring
    · simp [Fintype.sum_prod_type, weight, largest, count]
      ring
    · intro t
      simp [Fintype.sum_prod_type, weight, Matrix.det_fin_three, laplace, adjThree, edge,
        Fin.sum_univ_three]
      ring
