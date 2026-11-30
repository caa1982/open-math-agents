import OMAStatements.S_mo_20727
import Mathlib

open OMA.S_mo_20727

theorem OMA.solution : type_of% @OMA.S_mo_20727.main := by
  intro n x hn hx m q
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => (hx i).1
  have hs1 : ∑ i, x i ≤ n := by
    calc ∑ i, x i ≤ ∑ _i : Fin n, (1:ℝ) := Finset.sum_le_sum fun i _ => (hx i).2
      _ = n := by simp
  have hq : ∑ i, (x i)^2 ≤ ∑ i, x i := Finset.sum_le_sum fun i _ => by nlinarith [hx i]
  have hqm : q ≤ m := by simp only [q, m]; gcongr
  refine ⟨div_nonneg hs0 hn'.le, (div_le_one hn').mpr hs1, ?_⟩
  nlinarith
