import OMAStatements.S_mo_419285
import Mathlib

open OMA.S_mo_419285

theorem OMA.solution : type_of% @OMA.S_mo_419285.main := by
  intro f hf x b hb
  have heq : (fun t => deriv (fun s => (f s) ^ 2) t) = fun t => 2 * f t * deriv f t := by
    funext t
    have h : HasDerivAt (fun s => f s ^ 2) (2 * f t * deriv f t) t :=
      ((hf t).hasDerivAt.fun_pow 2).congr_deriv (by norm_num)
    exact h.deriv
  rw [heq]
  refine ⟨?_, by ring⟩
  exact (((hf x).hasDerivAt.const_mul (2:ℝ)).fun_mul hb).congr_deriv (by ring)
