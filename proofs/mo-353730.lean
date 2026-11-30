import OMAStatements.S_mo_353730
import Mathlib

open OMA.S_mo_353730
open MeasureTheory ProbabilityTheory

lemma swap_ne : Swap ≠ (1 : Mat) := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [Swap] at this

theorem OMA.solution : type_of% @OMA.S_mo_353730.main := by
  intro μ
  refine ⟨inferInstance, ?_, ?_, ?_, by simp, ?_, ?_⟩
  · simp [μ, Measure.map_fst_prod]
  · simp [μ, Measure.map_snd_prod]
  · intro ω
    simp only [X, Eigenvalues, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      one_mul, Matrix.conjTranspose_one, mul_one]
    congr 1
    funext i
    fin_cases i <;> simp [sq]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Swap, Matrix.mul_apply, Fin.sum_univ_two]
  · have h1 : {ω : ℝ × ℝ | (1 : Mat) = 1} = Set.univ := by ext; simp
    have h2 : {ω : ℝ × ℝ | Swap * (1 : Mat) = 1} = ∅ := by
      ext ω; simp [swap_ne]
    rw [h1, h2, measure_univ, measure_empty]
    exact one_ne_zero
