import OMAStatements.S_mo_172463
import Mathlib

open OMA.S_mo_172463

theorem OMA.solution : type_of% @OMA.S_mo_172463.main := by
  refine ⟨?_, ?_⟩
  · intro a p K i j
    fin_cases i <;> fin_cases j <;> simp [K, p, Fin.sum_univ_two] <;> ring
  · have hc : Continuous (fun a : ℝ => (a / (1 + a ^ 2)) ^ 2) := by
      have hne : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := fun x => by positivity
      fun_prop (disch := exact hne _)
    simpa using hc.tendsto 0
