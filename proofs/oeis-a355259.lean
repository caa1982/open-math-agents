import OMAStatements.S_oeis_a355259
import Mathlib

open OMA.S_oeis_a355259
open Polynomial

noncomputable def P (K : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.Icc 1 K, C ((((K.factorial / j) * (2 ^ j - 1) : ℕ) : ℚ) / ((K - j).factorial : ℚ)) *
    ascPochhammer ℚ (K - j)

lemma evalP (K m : ℕ) : (P K).eval (m : ℚ) = (A m K : ℚ) := by
  unfold P A
  rw [eval_finsetSum]
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hjK : j ≤ K := (Finset.mem_Icc.1 hj).2
  rw [eval_mul, eval_C, ascPochhammer_nat_eq_natCast_ascFactorial,
    Nat.ascFactorial_eq_factorial_mul_choose', show m + (K - j) - 1 = m + K - j - 1 by omega]
  have hf : ((K - j).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  push_cast
  field_simp

lemma degP (k : ℕ) : (P (k + 1)).natDegree ≤ k := by
  unfold P
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have := (Finset.mem_Icc.1 hj).1
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [ascPochhammer_natDegree]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a355259.main := by
  intro k n
  have hdeg : (P (k + 1)).degree < (Finset.range (k + 1)).card := by
    rw [Finset.card_range]
    exact (degree_le_of_natDegree_le (degP k)).trans_lt (by exact_mod_cast Nat.lt_succ_self k)
  have key := Lagrange.eq_interpolate_of_eval_eq (s := Finset.range (k + 1))
    (v := (Nat.cast : ℕ → ℚ)) (r := fun m => (A m (k + 1) : ℚ))
    (Nat.cast_injective.injOn) hdeg (fun m _ => evalP (k + 1) m)
  rw [← key, evalP]
