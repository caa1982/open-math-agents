import OMAStatements.S_mo_138619
import Mathlib

open OMA.S_mo_138619

theorem OMA.solution : type_of% @OMA.S_mo_138619.main := by
  intro a S P
  have hP : ∀ n, P n 0 = P n 1 := by
    intro n
    simp only [P, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one, Complex.exp_zero,
      Complex.exp_int_mul_two_pi_mul_I]
  refine ⟨hP, fun f hf => ?_⟩
  have h0 := hf 0
  have h1 := hf 1
  rw [show (fun n => P n 1) = fun n => P n 0 from funext fun n => (hP n).symm] at h1
  exact tendsto_nhds_unique h0 h1
