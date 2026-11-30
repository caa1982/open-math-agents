import OMAStatements.S_mo_424042
import Mathlib

open OMA.S_mo_424042

theorem OMA.solution : type_of% @OMA.S_mo_424042.main := by
  intro n u v w hu hv hw hs
  have key : ∑ i, ((u i - v i) ^ 2 + (v i - w i) ^ 2 + (w i - u i) ^ 2) =
      3 * (∑ i, (u i) ^ 2) + 3 * (∑ i, (v i) ^ 2) + 3 * (∑ i, (w i) ^ 2) -
        ∑ i, (u i + v i + w i) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hu, hv, hw, hs] at key
  have hz : ∑ i, ((u i - v i) ^ 2 + (v i - w i) ^ 2 + (w i - u i) ^ 2) = 0 := by linarith
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp hz
  constructor
  · funext i
    have := h0 i (Finset.mem_univ i)
    nlinarith [sq_nonneg (u i - v i), sq_nonneg (v i - w i), sq_nonneg (w i - u i)]
  · funext i
    have := h0 i (Finset.mem_univ i)
    nlinarith [sq_nonneg (u i - v i), sq_nonneg (v i - w i), sq_nonneg (w i - u i)]
