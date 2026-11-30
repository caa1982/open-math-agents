import OMAStatements.S_mo_219223
import Mathlib

open OMA.S_mo_219223

theorem OMA.solution : type_of% @OMA.S_mo_219223.main := by
  intro ε hε
  refine ⟨fun x hx i j hij => lt_trans hε (hx i j hij), fun h => ?_⟩
  have hm : (![0, ε] : Fin 2 → ℝ) ∈ config 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Real.dist_eq, hε.ne']
  have := h hm 0 1 (by decide)
  simp [Real.dist_eq, abs_of_pos hε] at this
