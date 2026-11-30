import OMAStatements.S_mo_446440
import Mathlib

open OMA.S_mo_446440

theorem OMA.solution : type_of% @OMA.S_mo_446440.main := by
  intro a b k1 k3 ep E u du ddu v dv hu hdu hv hducont hdducont hdvcont hv_a hv_b hode
  have hcu : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  have hcv : Continuous v := continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
  have hF : ∀ x, HasDerivAt
      (fun x => (k1 * Real.cos (u x) ^ 2 + k3 * Real.sin (u x) ^ 2) * du x * v x)
      (((k3-k1)*Real.sin (u x)*Real.cos (u x)*(du x)^2 -
        ep*E^2*Real.sin (u x)*Real.cos (u x))*v x +
      (k1*(Real.cos (u x))^2+k3*(Real.sin (u x))^2)*du x*dv x) x := by
    intro x
    have hK := ((((hu x).cos.pow 2).const_mul k1).add (((hu x).sin.pow 2).const_mul k3))
    have h := (hK.mul (hdu x)).mul (hv x)
    refine h.congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, show (2:ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
    linear_combination (v x) * hode x
  have hint : IntervalIntegrable (fun x => ((k3-k1)*Real.sin (u x)*Real.cos (u x)*(du x)^2 -
        ep*E^2*Real.sin (u x)*Real.cos (u x))*v x +
      (k1*(Real.cos (u x))^2+k3*(Real.sin (u x))^2)*du x*dv x) MeasureTheory.volume a b := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) hint]
  simp [hv_a, hv_b]
