import OMAStatements.S_mo_257610
import Mathlib

open OMA.S_mo_257610

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_257610.main := by
  refine ⟨Ideal.isPrime_bot, fun z => ⟨?_, ?_⟩⟩
  · exact RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨C c, by simp⟩)
  · intro h
    have hm : (X - C z) ∈ RingHom.ker (evalRingHom z) := by simp [RingHom.mem_ker]
    rw [← h, Ideal.mem_bot] at hm
    exact X_sub_C_ne_zero z hm
