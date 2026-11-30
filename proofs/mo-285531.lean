import OMAStatements.S_mo_285531
import Mathlib

open OMA.S_mo_285531

theorem OMA.solution : type_of% @OMA.S_mo_285531.main := by
  intro u
  have hd : ∀ s : ℝ, deriv (deriv (u s)) 0 = 2 * s := by
    intro s
    have h1 : ∀ x : ℝ, HasDerivAt (u s) (s * (2 * x)) x := fun x =>
      ((hasDerivAt_pow 2 x).const_mul s).congr_deriv (by norm_num)
    have h1' : deriv (u s) = fun x => s * (2 * x) := funext fun x => (h1 x).deriv
    rw [h1']
    have h2 : HasDerivAt (fun x : ℝ => s * (2 * x)) (2 * s) 0 :=
      (((hasDerivAt_id' (0:ℝ)).const_mul (2:ℝ)).const_mul s).congr_deriv (by ring)
    exact h2.deriv
  simp only [hd]
  norm_num
  rw [intervalIntegral.integral_const_mul, integral_id]
  norm_num
