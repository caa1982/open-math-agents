import OMAStatements.S_mo_273375
import Mathlib

open OMA.S_mo_273375

namespace HV273375

theorem core (g : ℝ → ℝ) (c : ℝ) (hc : 0 < c) (hg : Measurable g)
    (hb : ∀ t ∈ Set.Ioc (0:ℝ) 1, c ≤ g t ∧ g t ≤ 1) :
    HasSum (fun k : ℕ => ∫ t in (0:ℝ)..1, (1 - g t) ^ k) (∫ t in (0:ℝ)..1, (g t)⁻¹) := by
  have hc1 : c ≤ 1 := (hb 1 ⟨one_pos, le_rfl⟩).1.trans (hb 1 ⟨one_pos, le_rfl⟩).2
  have hI : Set.uIoc (0:ℝ) 1 = Set.Ioc 0 1 := Set.uIoc_of_le zero_le_one
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => (1 - c) ^ k)
  · intro k; exact ((measurable_const.sub hg).pow_const k).aestronglyMeasurable
  · intro k
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    rw [hI] at ht
    obtain ⟨h1, h2⟩ := hb t ht
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (by linarith)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) k
  · exact Filter.Eventually.of_forall
      (fun t _ => summable_geometric_of_lt_one (by linarith) (by linarith))
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall (fun t ht => ?_)
    rw [hI] at ht
    obtain ⟨h1, h2⟩ := hb t ht
    have := hasSum_geometric_of_lt_one (r := 1 - g t) (by linarith) (by linarith)
    rwa [sub_sub_cancel] at this

theorem ii (h : ℝ → ℝ) (hm : Measurable h) (hb : ∀ t ∈ Set.Ioc (0:ℝ) 1, |h t| ≤ 1) :
    IntervalIntegrable h MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact MeasureTheory.Measure.integrableOn_of_bounded (M := 1) (by simp) hm.aestronglyMeasurable
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc
      (fun t ht => by simpa [Real.norm_eq_abs] using hb t ht))

theorem a_bounds (t : ℝ) (ht : t ∈ Set.Ioc (0:ℝ) 1) :
    2 / Real.pi ≤ Real.sin (Real.pi * t / 2) / (Real.pi * t / 2) ∧
      Real.sin (Real.pi * t / 2) / (Real.pi * t / 2) ≤ 1 := by
  obtain ⟨h0, h1⟩ := ht
  have hy : 0 < Real.pi * t / 2 := by have := Real.pi_pos; positivity
  have hy' : Real.pi * t / 2 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  constructor
  · rw [le_div_iff₀ hy]; exact Real.mul_le_sin hy.le hy'
  · rw [div_le_one hy]; exact Real.sin_le hy.le

theorem binom (x : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (-1:ℝ) ^ j * (k.choose j) * x ^ j = (1 - x) ^ k := by
  rw [show (1 - x) = (-x) + 1 by ring, add_pow]
  apply Finset.sum_congr rfl
  intro j _
  rw [one_pow, mul_one, neg_pow]; ring

end HV273375

open HV273375 in
theorem OMA.solution : type_of% @OMA.S_mo_273375.main := by
  intro n
  dsimp only
  set a : ℝ → ℝ := fun t => Real.sin (Real.pi * t / 2) / (Real.pi * t / 2) with ha
  have am : Measurable a :=
    ((Real.continuous_sin.comp (by fun_prop)).measurable).div
      ((by fun_prop : Continuous fun t : ℝ => Real.pi * t / 2).measurable)
  have hpi : 0 < 2 / Real.pi := by have := Real.pi_pos; positivity
  have hq : ∀ t : ℝ, (Real.pi * t / 2) / Real.sin (Real.pi * t / 2) = (a t)⁻¹ := by
    intro t; simp only [ha, inv_div]
  have hf : ∀ m : ℕ, f (m : ℤ) = ∫ t in (0:ℝ)..1, ((a t)⁻¹) ^ (2 * m) := by
    intro m
    unfold f
    congr 1; funext t
    rw [hq, show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hfn : ∀ m : ℕ, f (-(m : ℤ)) = ∫ t in (0:ℝ)..1, (a t) ^ (2 * m) := by
    intro m
    unfold f
    congr 1; funext t
    rw [hq, show (2 * (-(m : ℤ))) = -((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, inv_pow, inv_inv]
  have abd : ∀ t ∈ Set.Ioc (0:ℝ) 1, 0 ≤ a t ∧ a t ≤ 1 := fun t ht =>
    ⟨hpi.le.trans (a_bounds t ht).1, (a_bounds t ht).2⟩
  constructor
  · have hcore := core (fun t => a t ^ (2 * n)) ((2 / Real.pi) ^ (2 * n)) (by positivity)
      (am.pow_const _) (fun t ht => ⟨pow_le_pow_left₀ hpi.le (a_bounds t ht).1 _,
        pow_le_one₀ (abd t ht).1 (abd t ht).2⟩)
    convert hcore using 1
    · funext k
      have e1 : ∀ j ∈ Finset.range (k + 1), (-1:ℝ) ^ j * (k.choose j) * f (-(n:ℤ) * j) =
          ∫ t in (0:ℝ)..1, (-1:ℝ) ^ j * (k.choose j) * (a t ^ (2 * n)) ^ j := by
        intro j _
        rw [intervalIntegral.integral_const_mul,
          show -(n:ℤ) * (j:ℤ) = -((n * j : ℕ) : ℤ) by push_cast; ring, hfn]
        congr 2; funext t; rw [← pow_mul, mul_assoc]
      rw [Finset.sum_congr rfl e1, ← intervalIntegral.integral_finsetSum]
      · congr 1; funext t; exact binom _ k
      · intro j _
        refine (ii _ ((am.pow_const _).pow_const _) (fun t ht => ?_)).const_mul _
        rw [abs_of_nonneg (by have := (abd t ht).1; positivity)]
        exact pow_le_one₀ (by have := (abd t ht).1; positivity)
          (pow_le_one₀ (abd t ht).1 (abd t ht).2)
    · rw [hf]; congr 1; funext t; rw [inv_pow]
  · set w : ℝ := (2 / Real.pi) ^ (2 * n) with hw
    have hw0 : w ≠ 0 := by positivity
    have gb : ∀ t ∈ Set.Ioc (0:ℝ) 1, 2 / Real.pi ≤ 2 / Real.pi * (a t)⁻¹ ∧
        2 / Real.pi * (a t)⁻¹ ≤ 1 := by
      intro t ht
      obtain ⟨h1, h2⟩ := a_bounds t ht
      have hapos : 0 < a t := hpi.trans_le h1
      constructor
      · rw [← div_eq_mul_inv, le_div_iff₀ hapos]; exact mul_le_of_le_one_right hpi.le h2
      · rw [← div_eq_mul_inv, div_le_one hapos]; exact h1
    have hcore := core (fun t => (2 / Real.pi * (a t)⁻¹) ^ (2 * n)) ((2 / Real.pi) ^ (2 * n))
      (by positivity) ((measurable_const.mul am.inv).pow_const _)
      (fun t ht => ⟨pow_le_pow_left₀ hpi.le (gb t ht).1 _,
        pow_le_one₀ (hpi.le.trans (gb t ht).1) (gb t ht).2⟩)
    have hT : (fun k : ℕ => w * ∑ j ∈ Finset.range (k + 1),
        (-1:ℝ) ^ j * (k.choose j) * w ^ j * f ((n:ℤ) * j)) =
        fun k : ℕ => w * ∫ t in (0:ℝ)..1, (1 - (2 / Real.pi * (a t)⁻¹) ^ (2 * n)) ^ k := by
      funext k
      congr 1
      have e1 : ∀ j ∈ Finset.range (k + 1), (-1:ℝ) ^ j * (k.choose j) * w ^ j * f ((n:ℤ) * j) =
          ∫ t in (0:ℝ)..1, (-1:ℝ) ^ j * (k.choose j) *
            ((2 / Real.pi * (a t)⁻¹) ^ (2 * n)) ^ j := by
        intro j _
        rw [show (n:ℤ) * (j:ℤ) = ((n * j : ℕ) : ℤ) by push_cast; ring, hf, mul_assoc,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        congr 1; funext t
        rw [hw, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc 2 n j]
      rw [Finset.sum_congr rfl e1, ← intervalIntegral.integral_finsetSum]
      · congr 1; funext t; exact binom _ k
      · intro j _
        refine (ii _ (((measurable_const.mul am.inv).pow_const _).pow_const _)
          (fun t ht => ?_)).const_mul _
        have h0 : 0 ≤ 2 / Real.pi * (a t)⁻¹ := hpi.le.trans (gb t ht).1
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_one₀ (by positivity) (pow_le_one₀ h0 (gb t ht).2)
    have hL : f (-(n:ℤ)) =
        w * ∫ t in (0:ℝ)..1, ((2 / Real.pi * (a t)⁻¹) ^ (2 * n))⁻¹ := by
      rw [hfn, ← intervalIntegral.integral_const_mul]
      congr 1; funext t
      rw [mul_pow, mul_inv, ← mul_assoc, ← hw, mul_inv_cancel₀ hw0, one_mul, inv_pow, inv_inv]
    rw [hT, hL]
    exact hcore.mul_left w
