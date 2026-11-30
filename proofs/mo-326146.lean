import OMAStatements.S_mo_326146
import Mathlib

open OMA.S_mo_326146

theorem OMA.solution : type_of% @OMA.S_mo_326146.main := by
  intro n p hn
  let M : Matrix (Fin n) (Fin 10) ℂ := fun i j => monomials (p i) j
  have hk : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp only [Module.finrank_fin_fun]; omega)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hk
  refine ⟨c, hc0, fun i => ?_⟩
  have h : ∑ j, monomials (p i) j * c j = 0 := congrFun (LinearMap.mem_ker.1 hc) i
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _
