import OMAStatements.S_mo_23556
import Mathlib

open OMA.S_mo_23556

/-- Disproof of part (2), uniqueness of the fixed point, for the generic exponent gamma = 1/2 with
lambda = 1: columns x1 = (1,0), x2 = (1,1) (linearly independent), y = (9/8, 0). Both (3/8, 0) and
(0, 3/16) are fixed points of the cyclic thresholding update. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_23556.main) := by
  intro h
  let X : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![1, 1]]
  let y : Fin 2 → ℝ := ![9/8, 0]
  have hX : LinearIndependent ℝ X := by
    rw [show X = ![X 0, X 1] from by ext i j; fin_cases i <;> rfl]
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrFun hst 0
    have h1 := congrFun hst 1
    simp [X] at h0 h1
    constructor <;> linarith
  have key := (h 2 1 X y 1 (1/2) hX one_pos (by norm_num)).2 ![3/8, 0] ![0, 3/16]
  have hA : ∀ i, coefficient X y 1 (1/2) ![3/8, 0] i = ![(3:ℝ)/8, 0] i := by
    intro i
    fin_cases i
    · simp only [coefficient]
      simp [X, y, Fin.sum_univ_succ]
      norm_num
    · simp only [coefficient]
      simp [X, y, Fin.sum_univ_succ]
      norm_num
  have hB : ∀ i, coefficient X y 1 (1/2) ![0, 3/16] i = ![(0:ℝ), 3/16] i := by
    intro i
    fin_cases i
    · simp only [coefficient]
      simp [X, y, Fin.sum_univ_succ]
      norm_num
    · simp only [coefficient]
      simp [X, y, Fin.sum_univ_succ]
      norm_num
  have := congrFun (key hA hB) 0
  norm_num at this
