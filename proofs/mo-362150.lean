import OMAStatements.S_mo_362150
import Mathlib

open OMA.S_mo_362150

theorem OMA.solution : type_of% @OMA.S_mo_362150.main := by
  have e1 : {x : ℝ | |x| ≤ 1} = Set.Icc (-1) 1 := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  have e2 : {x : ℝ | |2 * x| ≤ 1} = Set.Icc (-1 / 2) (1 / 2) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e1, e2, Real.volume_Icc, Real.volume_Icc]
  constructor <;> norm_num
