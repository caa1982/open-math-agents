import OMAStatements.S_mo_366629
import Mathlib

open OMA.S_mo_366629

theorem OMA.solution : type_of% @OMA.S_mo_366629.main := by
  intro x hx t
  have hX : ∀ s, HasDerivAt (fun u => ∫ v in (0 : ℝ)..u, x v) (x s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hx.intervalIntegrable _ _)
      hx.aestronglyMeasurable.stronglyMeasurableAtFilter hx.continuousAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := t)
    (u := fun u => ∫ v in (0 : ℝ)..u, x v) (u' := x) (v := fun s => s) (v' := fun _ => 1)
    (fun s _ => hX s) (fun s _ => hasDerivAt_id s) (hx.intervalIntegrable _ _)
    intervalIntegrable_const
  simp only [mul_one, intervalIntegral.integral_same, zero_mul, sub_zero] at hibp
  rw [hibp]
  have e : (fun s => (t - s) * x s) = fun s => t * x s - x s * s := by
    funext s; ring
  rw [e, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
  · ring
  · exact (continuous_const.mul hx).intervalIntegrable _ _
  · exact (hx.mul continuous_id).intervalIntegrable _ _
