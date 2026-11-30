import OMAStatements.S_mo_145702
import Mathlib

open OMA.S_mo_145702

theorem OMA.solution : type_of% @OMA.S_mo_145702.main := by
  intro α β w y z x hy hz hx
  have hF : ∀ t, HasDerivAt (fun s => y s + z s + x s) 0 t := by
    intro t
    have := ((hy t).add (hz t)).add (hx t)
    have h2 : -(1-α)*y t*w t - α*y t*z t + ((1-α)*y t*w t + (α*y t-β)*z t) + β*z t = 0 := by ring
    rw [h2] at this
    exact this
  intro t
  exact is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt) (fun t => (hF t).deriv) t 0
