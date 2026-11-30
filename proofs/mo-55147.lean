import OMAStatements.S_mo_55147
import Mathlib

open OMA.S_mo_55147
open Real ProbabilityTheory Set

namespace HV22M55147

lemma beta21 : ProbabilityTheory.beta 2 1 = 1 / 2 := by
  have h3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  unfold ProbabilityTheory.beta
  rw [show (2 : ℝ) + 1 = 3 by norm_num, h3, Real.Gamma_two, Real.Gamma_one]; norm_num

lemma betau (u : ℝ) : ProbabilityTheory.beta u (1 - u) = π / Real.sin (π * u) := by
  unfold ProbabilityTheory.beta
  rw [show u + (1 - u) = 1 by ring, Real.Gamma_one, div_one, Real.Gamma_mul_Gamma_one_sub]

lemma integrand (x : ℝ) (hx : x ∈ Ioo 0 1) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    betaPDFReal u (1 - u) x * betaPDFReal 2 1 u =
      2 / (π * x) * (u * Real.sin (π * u) * Real.exp (Real.log (x / (1 - x)) * u)) := by
  obtain ⟨h0, h1⟩ := hu
  rcases eq_or_lt_of_le h0 with h | h0'
  · subst h; simp [betaPDFReal]
  rcases eq_or_lt_of_le h1 with h | h1'
  · subst h; simp [betaPDFReal]
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hsin : 0 < Real.sin (π * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  unfold betaPDFReal
  rw [if_pos ⟨hx.1, hx.2⟩, if_pos ⟨h0', h1'⟩, betau u, beta21,
    show (2 : ℝ) - 1 = 1 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num,
    show 1 - u - 1 = -u by ring, Real.rpow_one, Real.rpow_zero, Real.rpow_sub_one hx0.ne',
    Real.rpow_neg hx1.le,
    ← Real.rpow_def_of_pos (div_pos hx0 hx1), Real.div_rpow hx0.le hx1.le]
  have hp : (0 : ℝ) < (1 - x) ^ u := Real.rpow_pos_of_pos hx1 u
  have hq : (0 : ℝ) < x ^ u := Real.rpow_pos_of_pos hx0 u
  field_simp

lemma deriv_F (L : ℝ) (hD : L ^ 2 + π ^ 2 ≠ 0) (u : ℝ) :
    HasDerivAt (fun y => Real.exp (L * y) *
        (y * (L * Real.sin (π * y) - π * Real.cos (π * y)) / (L ^ 2 + π ^ 2) -
          ((L ^ 2 - π ^ 2) * Real.sin (π * y) - 2 * L * π * Real.cos (π * y)) /
            (L ^ 2 + π ^ 2) ^ 2))
      (u * Real.sin (π * u) * Real.exp (L * u)) u := by
  have h1 : HasDerivAt (fun y => Real.exp (L * y)) (Real.exp (L * u) * (L * 1)) u :=
    ((hasDerivAt_id' u).const_mul L).exp
  have hs : HasDerivAt (fun y => Real.sin (π * y)) (Real.cos (π * u) * (π * 1)) u :=
    ((hasDerivAt_id' u).const_mul π).sin
  have hc : HasDerivAt (fun y => Real.cos (π * y)) (-Real.sin (π * u) * (π * 1)) u :=
    ((hasDerivAt_id' u).const_mul π).cos
  have hG := (((hasDerivAt_id' u).mul ((hs.const_mul L).sub (hc.const_mul π))).div_const
    (L ^ 2 + π ^ 2)).sub (((hs.const_mul (L ^ 2 - π ^ 2)).sub
      (hc.const_mul (2 * L * π))).div_const ((L ^ 2 + π ^ 2) ^ 2))
  refine (h1.mul hG).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply]
  field_simp
  ring

end HV22M55147

theorem OMA.solution : type_of% @OMA.S_mo_55147.main := by
  intro x hx
  dsimp only
  have hx0 : 0 < x := hx.1
  set L := Real.log (x / (1 - x)) with hL
  have hDpos : 0 < L ^ 2 + π ^ 2 := by positivity
  have hD : L ^ 2 + π ^ 2 ≠ 0 := hDpos.ne'
  have e1 : (∫ u in (0 : ℝ)..1, betaPDFReal u (1 - u) x * betaPDFReal 2 1 u) =
      ∫ u in (0 : ℝ)..1, 2 / (π * x) * (u * Real.sin (π * u) * Real.exp (L * u)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    exact HV22M55147.integrand x hx u hu
  rw [e1, intervalIntegral.integral_const_mul]
  have hcont : Continuous (fun u : ℝ => u * Real.sin (π * u) * Real.exp (L * u)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => HV22M55147.deriv_F L hD u) (hcont.intervalIntegrable 0 1)]
  simp only [mul_one, mul_zero, Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero,
    Real.exp_zero]
  field_simp
  ring
