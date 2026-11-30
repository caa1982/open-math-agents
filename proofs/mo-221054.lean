import OMAStatements.S_mo_221054
import Mathlib

open OMA.S_mo_221054

open Filter Topology MeasureTheory

namespace OMA.S_mo_221054

/-- The integrand of the arcs around `a i`, as a function of the angle. -/
noncomputable def hvG (a ε : ℝ) (φ : ℝ) : ℂ :=
  integrand a (a * Complex.I + ε * Complex.exp (φ * Complex.I)) *
    (ε * Complex.exp (φ * Complex.I) * Complex.I)

theorem hv_even (a : ℝ) (w : ℂ) : integrand a (-w) = integrand a w := by
  unfold integrand
  rw [show (Real.pi : ℂ) * -w = -(Real.pi * w) by ring, Complex.tanh_neg]
  ring_nf

theorem hv_exp_add_pi (φ : ℝ) :
    Complex.exp (((φ + Real.pi : ℝ) : ℂ) * Complex.I) = -Complex.exp (φ * Complex.I) := by
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

theorem hv_g2 (a ε φ : ℝ) :
    integrand a (-(a * Complex.I) + ε * Complex.exp (φ * Complex.I)) *
      (ε * Complex.exp (φ * Complex.I) * Complex.I) = -(hvG a ε (φ + Real.pi)) := by
  unfold hvG
  rw [hv_exp_add_pi]
  have : (a : ℂ) * Complex.I + ε * -Complex.exp (φ * Complex.I) =
      -(-(a * Complex.I) + ε * Complex.exp (φ * Complex.I)) := by ring
  rw [this, hv_even]
  ring

theorem hv_periodic (a ε : ℝ) : Function.Periodic (hvG a ε) (2 * Real.pi) := by
  intro φ
  unfold hvG
  have : Complex.exp (((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp (φ * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [this]

theorem hv_int_gap (t : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℤ, |t + k| < δ → t + k = 0 := by
  by_cases h : ∃ k0 : ℤ, t + k0 ≠ 0 ∧ |t + k0| < 1 / 2
  · obtain ⟨k0, hk0, hk1⟩ := h
    refine ⟨|t + k0|, abs_pos.2 hk0, fun k hk => ?_⟩
    have h1 : |t + k| < 1 / 2 := lt_trans hk hk1
    have h2 : |((k : ℝ) - k0)| < 1 := by
      have := abs_sub (t + k) (t + k0)
      rw [show t + (k : ℝ) - (t + k0) = k - k0 by ring] at this
      linarith
    have h3 : k = k0 := by
      rw [abs_lt] at h2
      have e1 : ((k - k0 : ℤ) : ℝ) < 1 := by push_cast; linarith
      have e2 : (-1 : ℝ) < ((k - k0 : ℤ) : ℝ) := by push_cast; linarith
      have e1' : k - k0 < 1 := by exact_mod_cast e1
      have e2' : -1 < k - k0 := by exact_mod_cast e2
      omega
    subst h3
    exact absurd hk (lt_irrefl _)
  · refine ⟨1 / 2, by norm_num, fun k hk => ?_⟩
    by_contra hne
    exact h ⟨k, hne, hk⟩

theorem hv_cosh_ne (a ε : ℝ) (hgood : ∀ k : ℤ, |a + 1 / 2 + k| ≠ ε) (z : ℂ)
    (hz : z ∈ Metric.sphere (a * Complex.I) ε) : Complex.cosh (Real.pi * z) ≠ 0 := by
  intro h0
  rw [← Complex.cos_mul_I, Complex.cos_eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hzI : z * Complex.I = (2 * k + 1) / 2 := by
    have : (Real.pi : ℂ) * (z * Complex.I) = Real.pi * ((2 * k + 1) / 2) := by
      rw [← mul_assoc, hk]; ring
    exact mul_left_cancel₀ hpi this
  rw [mem_sphere_iff_norm] at hz
  have : ‖z - a * Complex.I‖ = ‖(z - a * Complex.I) * Complex.I‖ := by
    rw [norm_mul, Complex.norm_I, mul_one]
  rw [this] at hz
  have e : (z - a * Complex.I) * Complex.I = ((a + 1 / 2 + k : ℝ) : ℂ) := by
    rw [sub_mul, hzI, mul_assoc, Complex.I_mul_I]
    push_cast
    ring
  rw [e, Complex.norm_real, Real.norm_eq_abs] at hz
  exact hgood k hz

theorem hv_tanh_bound (a ε : ℝ) (hε : 0 < ε) (hgood : ∀ k : ℤ, |a + 1 / 2 + k| ≠ ε) :
    ∃ T : ℝ, ∀ z ∈ Metric.sphere (a * Complex.I) ε, ‖Complex.tanh (Real.pi * z)‖ ≤ T := by
  apply (isCompact_sphere _ _).exists_bound_of_continuousOn
  intro z hz
  apply ContinuousAt.continuousWithinAt
  have hc := hv_cosh_ne a ε hgood z hz
  have : (fun z : ℂ => Complex.tanh (Real.pi * z)) =
      fun z => Complex.sinh (Real.pi * z) / Complex.cosh (Real.pi * z) := by
    funext z; exact Complex.tanh_eq_sinh_div_cosh _
  rw [this]
  exact ((Complex.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousAt).div
    ((Complex.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousAt) hc

theorem hv_log_bound (w : ℂ) (m M : ℝ) (hm : 0 < m) (h1 : m ≤ ‖w‖) (h2 : ‖w‖ ≤ M) :
    ‖Complex.log w‖ ≤ M + m⁻¹ + Real.pi := by
  have hw : 0 < ‖w‖ := lt_of_lt_of_le hm h1
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  have ha := Complex.abs_arg_le_pi w
  have l1 := Real.log_le_sub_one_of_pos hw
  have l2 := Real.log_le_sub_one_of_pos (inv_pos.2 hw)
  rw [Real.log_inv] at l2
  have l3 : ‖w‖⁻¹ ≤ m⁻¹ := inv_anti₀ hm h1
  have l4 : 0 < m⁻¹ := inv_pos.2 hm
  have : |Real.log ‖w‖| ≤ M + m⁻¹ := by
    rw [abs_le]; constructor <;> linarith
  linarith

theorem hv_meas (a ε : ℝ) : Measurable (hvG a ε) := by
  unfold hvG integrand
  have ht : Measurable Complex.tanh := by
    have : Complex.tanh = fun z => Complex.sinh z / Complex.cosh z := by
      funext z; exact Complex.tanh_eq_sinh_div_cosh _
    rw [this]
    exact Complex.continuous_sinh.measurable.div Complex.continuous_cosh.measurable
  have hz : Continuous fun φ : ℝ => (a : ℂ) * Complex.I + ε * Complex.exp (φ * Complex.I) := by
    fun_prop
  refine Measurable.mul (Measurable.mul (Measurable.mul hz.measurable ?_) ?_) (by fun_prop)
  · exact ht.comp (continuous_const.mul hz).measurable
  · exact Complex.measurable_log.comp ((hz.pow 2).add continuous_const).measurable

theorem hv_bound (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) (hεa : ε < a)
    (hgood : ∀ k : ℤ, |a + 1 / 2 + k| ≠ ε) : ∃ C : ℝ, ∀ φ, ‖hvG a ε φ‖ ≤ C := by
  obtain ⟨T, hT⟩ := hv_tanh_bound a ε hε hgood
  refine ⟨(2 * a) * max T 0 * (3 * a * ε + (ε * a)⁻¹ + Real.pi) * ε, fun φ => ?_⟩
  unfold hvG integrand
  set e := Complex.exp (φ * Complex.I) with he
  have hen : ‖e‖ = 1 := by rw [he, Complex.norm_exp_ofReal_mul_I]
  set z := (a : ℂ) * Complex.I + ε * e with hzdef
  have hzs : z ∈ Metric.sphere (a * Complex.I) ε := by
    rw [mem_sphere_iff_norm, hzdef, add_sub_cancel_left, norm_mul, hen, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hε, mul_one]
  have hnI : ‖(a : ℂ) * Complex.I‖ = a := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have hεe : ‖(ε : ℂ) * e‖ = ε := by
    rw [norm_mul, hen, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε, mul_one]
  have hz1 : ‖z‖ ≤ 2 * a := by
    rw [hzdef]; refine (norm_add_le _ _).trans ?_; rw [hnI, hεe]; linarith
  have hw : z ^ 2 + (a : ℂ) ^ 2 = (ε * e) * (2 * (a * Complex.I) + ε * e) := by
    rw [hzdef]; ring_nf; rw [Complex.I_sq]; ring
  have hq1 : a ≤ ‖2 * ((a : ℂ) * Complex.I) + ε * e‖ := by
    have := norm_sub_norm_le (2 * ((a : ℂ) * Complex.I)) (-(ε * e))
    rw [sub_neg_eq_add, norm_neg, hεe, norm_mul, hnI] at this
    norm_num at this
    linarith
  have hq2 : ‖2 * ((a : ℂ) * Complex.I) + ε * e‖ ≤ 3 * a := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hnI, hεe]; norm_num; linarith
  have hwn : ‖z ^ 2 + (a : ℂ) ^ 2‖ = ε * ‖2 * ((a : ℂ) * Complex.I) + ε * e‖ := by
    rw [hw, norm_mul, hεe]
  have hlog := hv_log_bound (z ^ 2 + (a : ℂ) ^ 2) (ε * a) (3 * a * ε) (by positivity)
    (by rw [hwn]; exact mul_le_mul_of_nonneg_left hq1 hε.le)
    (by rw [hwn]; nlinarith)
  have htan : ‖Complex.tanh (Real.pi * z)‖ ≤ max T 0 := (hT z hzs).trans (le_max_left _ _)
  have hlast : ‖(ε : ℂ) * e * Complex.I‖ = ε := by rw [norm_mul, hεe, Complex.norm_I, mul_one]
  rw [norm_mul, norm_mul, norm_mul, hlast]
  have p1 : 0 ≤ ‖z‖ := norm_nonneg _
  have p2 : 0 ≤ ‖Complex.tanh (Real.pi * z)‖ := norm_nonneg _
  have p3 : 0 ≤ ‖Complex.log (z ^ 2 + (a : ℂ) ^ 2)‖ := norm_nonneg _
  have := mul_le_mul (mul_le_mul hz1 htan p2 (by positivity)) hlog p3 (by positivity)
  exact mul_le_mul_of_nonneg_right this hε.le

theorem hv_ii (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) (hεa : ε < a)
    (hgood : ∀ k : ℤ, |a + 1 / 2 + k| ≠ ε) (x y : ℝ) : IntervalIntegrable (hvG a ε) volume x y := by
  obtain ⟨C, hC⟩ := hv_bound a ε ha hε hεa hgood
  have hm := (hv_meas a ε).aestronglyMeasurable (μ := volume)
  constructor
  · exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hm (Eventually.of_forall hC)
  · exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hm (Eventually.of_forall hC)

theorem hv_zero (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) (hεa : ε < a)
    (hgood : ∀ k : ℤ, |a + 1 / 2 + k| ≠ ε) :
    (arcIntegral (integrand a) (a * Complex.I) ε (Real.pi / 2) (-Real.pi)
          + arcIntegral (integrand a) (a * Complex.I) ε Real.pi (Real.pi / 2))
        + (arcIntegral (integrand a) (-(a * Complex.I)) ε Real.pi (-(Real.pi / 2))
          + arcIntegral (integrand a) (-(a * Complex.I)) ε (-(Real.pi / 2)) (-Real.pi)) = 0 := by
  have hI := hv_ii a ε ha hε hεa hgood
  unfold arcIntegral
  simp only [hv_g2, intervalIntegral.integral_neg]
  have c1 := intervalIntegral.integral_comp_add_right (hvG a ε) (a := Real.pi) (b := -(Real.pi / 2)) Real.pi
  have c2 := intervalIntegral.integral_comp_add_right (hvG a ε) (a := -(Real.pi / 2)) (b := -Real.pi) Real.pi
  change (∫ φ in Real.pi / 2..-Real.pi, hvG a ε φ) + (∫ φ in Real.pi..Real.pi / 2, hvG a ε φ) +
    (-(∫ φ in Real.pi..-(Real.pi / 2), hvG a ε (φ + Real.pi)) +
      -(∫ φ in -(Real.pi / 2)..-Real.pi, hvG a ε (φ + Real.pi))) = 0
  rw [c1, c2]
  rw [show Real.pi + Real.pi = 2 * Real.pi by ring, show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring,
    show -Real.pi + Real.pi = 0 by ring]
  rw [add_comm (∫ φ in Real.pi / 2..-Real.pi, hvG a ε φ),
    intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _)]
  rw [← neg_add, intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _)]
  rw [intervalIntegral.integral_symm, intervalIntegral.integral_symm 0]
  have hp := (hv_periodic a ε).intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hp
  rw [hp]
  ring

end OMA.S_mo_221054

theorem OMA.solution : type_of% @OMA.S_mo_221054.main := by
  intro a ha
  obtain ⟨δ, hδ, hδk⟩ := OMA.S_mo_221054.hv_int_gap (a + 1 / 2)
  apply tendsto_const_nhds.congr'
  have hmem : Set.Ioo (0 : ℝ) (min δ a) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (lt_min hδ ha)
  filter_upwards [hmem] with ε hε
  obtain ⟨h0, h1⟩ := hε
  have hgood : ∀ k : ℤ, |a + 1 / 2 + k| ≠ ε := by
    intro k hk
    have := hδk k (by rw [hk]; exact lt_of_lt_of_le h1 (min_le_left _ _))
    rw [this, abs_zero] at hk
    linarith
  exact (OMA.S_mo_221054.hv_zero a ε ha h0 (lt_of_lt_of_le h1 (min_le_right _ _)) hgood).symm
