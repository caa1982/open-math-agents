import OMAStatements.S_mo_438471
import Mathlib

open OMA.S_mo_438471

theorem OMA.solution : type_of% @OMA.S_mo_438471.main := by
  refine ⟨fun A hA => ?_, isConnected_Ioi, isConnected_Iio, ?_⟩
  · have h00 := congrFun (congrFun hA 0) 0
    have h11 := congrFun (congrFun hA 1) 1
    have h10 := congrFun (congrFun hA 1) 0
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h00 h11 h10
    refine ⟨A 0 1, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [J] <;> linarith
    · rw [Matrix.det_fin_two]
      have e0 : A 0 0 = 0 := by linarith
      have e1 : A 1 1 = 0 := by linarith
      have e2 : A 1 0 = -A 0 1 := by linarith
      rw [e0, e1, e2]; ring
  · ext t
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h)
      · exact h.ne'
      · exact h.ne
    · intro h
      rcases lt_or_gt_of_ne h with h | h
      · exact Or.inr h
      · exact Or.inl h
