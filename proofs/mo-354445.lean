import OMAStatements.S_mo_354445
import Mathlib

open OMA.S_mo_354445

theorem OMA.solution : type_of% @OMA.S_mo_354445.main := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hI : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1 : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
  rw [hI, Finset.sum_powerset_insert h1, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro A hA
  have hA1 : (1 : ℕ) ∉ A := fun h => h1 (Finset.mem_powerset.mp hA h)
  rw [Finset.card_insert_of_notMem hA1, Finset.prod_insert hA1, one_mul, pow_succ]
  ring
