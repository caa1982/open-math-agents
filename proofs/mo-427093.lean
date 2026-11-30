import OMAStatements.S_mo_427093
import Mathlib

open OMA.S_mo_427093

namespace OMA.S18_427093
open MeasureTheory Set Filter Topology

/-- The counterexample density `1 + sin t` (continuous, nonnegative). -/
noncomputable def g (t : ℝ) : ℝ := 1 + Real.sin t

lemma g_nonneg (t : ℝ) : 0 ≤ g t := by
  unfold g; linarith [Real.neg_one_le_sin t]

lemma integ (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun t => Real.exp (-(s * t)) * g t) (Ioi 0) := by
  have h2 : IntegrableOn (fun t => 2 * Real.exp (-s * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hs).const_mul 2
  refine h2.mono' ?_ ?_
  · exact (by unfold g; fun_prop : Continuous fun t => Real.exp (-(s * t)) * g t).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, abs_of_nonneg (g_nonneg t), neg_mul]
    have : g t ≤ 2 := by unfold g; linarith [Real.sin_le_one t]
    have he := Real.exp_pos (-(s * t))
    nlinarith

lemma lap (s : ℝ) (hs : 0 < s) : laplace g s = 1 / s + 1 / (1 + s ^ 2) := by
  have hs2 : 0 < 1 + s ^ 2 := by positivity
  let G : ℝ → ℝ := fun t =>
    Real.exp (-(s * t)) * (-(1 / s) - (s * Real.sin t + Real.cos t) / (1 + s ^ 2))
  have hder : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt G (Real.exp (-(s * t)) * g t) t := by
    intro t _
    have h1 : HasDerivAt (fun t => Real.exp (-(s * t))) (Real.exp (-(s * t)) * (-(s * 1))) t :=
      ((hasDerivAt_id t).const_mul s).neg.exp
    have h2 : HasDerivAt (fun t => -(1 / s) - (s * Real.sin t + Real.cos t) / (1 + s ^ 2))
        (-((s * Real.cos t + -Real.sin t) / (1 + s ^ 2))) t :=
      ((((Real.hasDerivAt_sin t).const_mul s).add (Real.hasDerivAt_cos t)).div_const
        (1 + s ^ 2)).const_sub _
    refine (h1.mul h2).congr_deriv ?_
    unfold g
    field_simp
    ring
  have hcont : Continuous G := by fun_prop
  have hlim : Tendsto G atTop (𝓝 0) := by
    have hC : ∀ t, ‖G t‖ ≤ (1 / s + (s + 1) / (1 + s ^ 2)) * Real.exp (-(s * t)) := by
      intro t
      rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, mul_comm]
      gcongr
      rw [abs_le]
      have hsn := Real.sin_le_one t; have hsn' := Real.neg_one_le_sin t
      have hc := Real.cos_le_one t; have hc' := Real.neg_one_le_cos t
      have h1s : 0 < 1 / s := by positivity
      constructor
      · have : (s * Real.sin t + Real.cos t) / (1 + s ^ 2) ≤ (s + 1) / (1 + s ^ 2) := by
          gcongr; nlinarith
        have : 0 ≤ (s + 1) / (1 + s ^ 2) := by positivity
        linarith
      · have : -((s + 1) / (1 + s ^ 2)) ≤ (s * Real.sin t + Real.cos t) / (1 + s ^ 2) := by
          rw [← neg_div, div_le_div_iff_of_pos_right hs2]; nlinarith
        linarith
    refine squeeze_zero_norm hC ?_
    have : Tendsto (fun t => Real.exp (-(s * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hs)
    simpa using this.const_mul (1 / s + (s + 1) / (1 + s ^ 2))
  have := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hder (integ s hs) hlim
  unfold laplace
  rw [this]
  simp only [G, mul_zero, neg_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero, one_mul]
  ring

lemma ratio (lam : ℝ) (hl : 0 < lam) :
    Tendsto (fun τ => laplace g (τ * lam) / laplace g τ) (𝓝[>] 0) (𝓝 (lam ^ (-(1 : ℝ)))) := by
  let h : ℝ → ℝ := fun τ => (1 / lam + τ / (1 + (τ * lam) ^ 2)) / (1 + τ / (1 + τ ^ 2))
  have heq : ∀ τ ∈ Ioi (0 : ℝ), h τ = laplace g (τ * lam) / laplace g τ := by
    intro τ hτ
    have hτ' : 0 < τ := hτ
    rw [lap _ (mul_pos hτ' hl), lap _ hτ']
    simp only [h]
    field_simp
  have hc : ContinuousAt h 0 := by
    have d1 : ∀ τ : ℝ, 1 + (τ * lam) ^ 2 ≠ 0 := fun τ => by positivity
    have d2 : ∀ τ : ℝ, 1 + τ ^ 2 ≠ 0 := fun τ => by positivity
    have d3 : (1 : ℝ) + 0 / (1 + 0 ^ 2) ≠ 0 := by norm_num
    have : ContinuousAt (fun τ : ℝ => (1 / lam + τ / (1 + (τ * lam) ^ 2)) /
        (1 + τ / (1 + τ ^ 2))) 0 :=
      ContinuousAt.div (continuous_const.add (continuous_id.div (by fun_prop) d1)).continuousAt
        (continuous_const.add (continuous_id.div (by fun_prop) d2)).continuousAt d3
    exact this
  have h0 : h 0 = lam ^ (-(1 : ℝ)) := by
    simp only [h, Real.rpow_neg_one]
    norm_num
  rw [← h0]
  refine Tendsto.congr' ?_ (tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto)
  filter_upwards [self_mem_nhdsWithin] with τ hτ using heq τ hτ

lemma not_equiv :
    ¬ Asymptotics.IsEquivalent atTop (fun t => laplace g (1 / t))
        (fun t => t * g t * Real.Gamma 1) := by
  intro hE
  have hb := hE.isLittleO.bound (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
  obtain ⟨k, hk⟩ := exists_nat_gt (max N 1)
  have hkN : N < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hk1 : (1 : ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hk
  set t : ℝ := -(Real.pi / 2) + (k : ℝ) * (2 * Real.pi)
  have hpi := Real.pi_gt_three
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hNt : N ≤ t := by
    simp only [t]; nlinarith
  have ht0 : 0 < t := by
    simp only [t]; nlinarith
  have hsin : Real.sin t = -1 := by
    simp only [t, Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
  have hgt : g t = 0 := by unfold g; rw [hsin]; ring
  have := hN t hNt
  simp only [Pi.sub_apply, hgt, mul_zero, zero_mul, sub_zero, norm_zero] at this
  rw [lap _ (by positivity)] at this
  have hpos : 0 < 1 / (1 / t) + 1 / (1 + (1 / t) ^ 2) := by positivity
  rw [Real.norm_eq_abs, abs_of_pos hpos] at this
  linarith

end OMA.S18_427093

/-- The question asks whether the Tauberian hypothesis on the Laplace transform implies the
density relation. It does not: the continuous nonnegative density f(t) = 1 + sin t, with p = 1,
has Laplace transform 1/s + 1/(1+s^2), which satisfies the hypothesis, but t f(t) Gamma(1)
vanishes at t = -pi/2 + 2 pi k while the transform at 1/t is positive. This is the standard
reason a monotonicity condition on f is needed; the counterexample is a generic oscillating
density, not a boundary case. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427093.main) := by
  intro h
  exact OMA.S18_427093.not_equiv (h 1 OMA.S18_427093.g one_pos
    (fun t _ => OMA.S18_427093.g_nonneg t) OMA.S18_427093.integ
    OMA.S18_427093.ratio)
