import OMAStatements.S_mo_150708
import Mathlib

open OMA.S_mo_150708

theorem OMA.solution : type_of% @OMA.S_mo_150708.main := by
  refine ⟨?_, ?_⟩
  · intro z
    have h1 : deriv (fun w : ℂ => w ^ 4) = fun w => 4 * w ^ 3 := by
      funext w
      simp
    rw [h1]
    simp
    ring
  · intro x
    rw [Matrix.det_diagonal, Fin.prod_univ_four, Fin.prod_univ_four]
    ring
