import OMAStatements.S_mo_164803
import Mathlib

open OMA.S_mo_164803

/-! Disproof. The displayed equation does not follow from the conclusion of Lemma 10.2.3: take
A1 = A2 = 1 and S t = log t + 1 + t^(-1/4), which satisfies the lemma's conclusion with C = 1.
Then I x minus the claimed main term equals the integral over [3, x] of
t^(-1/4) / (t (1 + log x - log t)), which is at least 1 / (8 (1 + log x)) (from the piece over
[3, 4]), and this is not O(x^(-1/4)). So the error term obtainable from the lemma alone is of order
1 / log x, not x^(-1/4). -/

lemma low (x : ℝ) (hx : 4 ≤ x) :
    1 / (8 * (1 + Real.log x)) ≤
      I (fun t => Real.log t + 1 + t ^ (-(1 / 4 : ℝ))) x - claimed 1 1 x := by
  have hx3 : (3 : ℝ) ≤ x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog : ContinuousOn Real.log (Set.Icc 3 x) :=
    Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1]))
  have hE : ContinuousOn (fun t : ℝ => t ^ (-(1 / 4 : ℝ))) (Set.Icc 3 x) :=
    continuousOn_id.rpow_const (fun t ht => Or.inl (ne_of_gt (show (0 : ℝ) < t by linarith [ht.1])))
  have hw : ∀ t ∈ Set.Icc (3 : ℝ) x, 1 ≤ 1 + Real.log x - Real.log t := by
    intro t ht
    have := Real.log_le_log (by linarith [ht.1]) ht.2
    linarith
  have hden : ContinuousOn (fun t : ℝ => t * (1 + Real.log x - Real.log t)) (Set.Icc 3 x) :=
    continuousOn_id.mul ((continuousOn_const.add continuousOn_const).sub hlog)
  have hden0 : ∀ t ∈ Set.Icc (3 : ℝ) x, t * (1 + Real.log x - Real.log t) ≠ 0 := by
    intro t ht
    have := hw t ht
    have : 0 < t := by linarith [ht.1]
    positivity
  have i1 : IntervalIntegrable (fun t => (Real.log t + 1 + t ^ (-(1 / 4 : ℝ))) /
      (t * (1 + Real.log x - Real.log t))) MeasureTheory.volume 3 x :=
    ContinuousOn.intervalIntegrable_of_Icc hx3 (((hlog.add continuousOn_const).add hE).div hden hden0)
  have i2 : IntervalIntegrable (fun t : ℝ => 1 / t) MeasureTheory.volume 3 x :=
    ContinuousOn.intervalIntegrable_of_Icc hx3
      (continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (show (0 : ℝ) < t by linarith [ht.1])))
  have i3 : IntervalIntegrable (fun t => 1 / (t * (1 + Real.log x - Real.log t)))
      MeasureTheory.volume 3 x :=
    ContinuousOn.intervalIntegrable_of_Icc hx3 (continuousOn_const.div hden hden0)
  have hE4 : ContinuousOn (fun t => t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t)))
      (Set.Icc 3 x) := hE.div hden hden0
  have i4 : IntervalIntegrable (fun t => t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t)))
      MeasureTheory.volume 3 x := ContinuousOn.intervalIntegrable_of_Icc hx3 hE4
  have key : I (fun t => Real.log t + 1 + t ^ (-(1 / 4 : ℝ))) x - claimed 1 1 x =
      ∫ t in (3 : ℝ)..x, t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t)) := by
    unfold I claimed
    beta_reduce
    rw [← intervalIntegral.integral_const_mul (-1 : ℝ),
      ← intervalIntegral.integral_const_mul (1 * Real.log x + 1 + 1),
      ← intervalIntegral.integral_add (i2.const_mul _) (i3.const_mul _),
      ← intervalIntegral.integral_sub i1 ((i2.const_mul _).add (i3.const_mul _))]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hx3] at ht
    have h0 := hden0 t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hw0 : 1 + Real.log x - Real.log t ≠ 0 := by linarith [hw t ht]
    field_simp
    ring
  rw [key]
  have hsub : (∫ t in (3 : ℝ)..4, t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t))) ≤
      ∫ t in (3 : ℝ)..x, t ^ (-(1 / 4 : ℝ)) / (t * (1 + Real.log x - Real.log t)) := by
    apply intervalIntegral.integral_mono_interval le_rfl (by norm_num) hx _ i4
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
    simp only [Pi.zero_apply]
    have := hw t ⟨ht.1.le, ht.2⟩
    have : 0 < t := by linarith [ht.1]
    positivity
  refine le_trans ?_ hsub
  have hconst : (∫ t in (3 : ℝ)..4, 1 / (8 * (1 + Real.log x))) = 1 / (8 * (1 + Real.log x)) := by
    rw [intervalIntegral.integral_const]; norm_num
  rw [← hconst]
  apply intervalIntegral.integral_mono_on (by norm_num) (by simp)
    (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (hE4.mono (Set.Icc_subset_Icc le_rfl hx)))
  intro t ht
  have ht3 : 3 ≤ t := ht.1
  have ht4 : t ≤ 4 := ht.2
  have hwt := hw t ⟨ht3, by linarith⟩
  have hwt2 : 1 + Real.log x - Real.log t ≤ 1 + Real.log x := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ t by linarith)
    linarith
  have hEt : (1 / 2 : ℝ) ≤ t ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg (by linarith), ← one_div]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : t ^ (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 < t * (1 + Real.log x - Real.log t) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hwt2 (show (0 : ℝ) ≤ t by linarith)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_164803.main) := by
  intro h
  have hint : ∀ x : ℝ, 3 ≤ x → IntervalIntegrable (fun t : ℝ => Real.log t + 1 + t ^ (-(1 / 4 : ℝ)))
      MeasureTheory.volume 3 x := by
    intro x hx
    refine ContinuousOn.intervalIntegrable_of_Icc hx ?_
    exact ((Real.continuousOn_log.mono (fun t ht => ne_of_gt (by linarith [ht.1]))).add continuousOn_const).add
      (continuousOn_id.rpow_const (fun t ht => Or.inl (ne_of_gt (show (0 : ℝ) < t by linarith [ht.1]))))
  have hbd : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      |(fun t : ℝ => Real.log t + 1 + t ^ (-(1 / 4 : ℝ))) t - (1 * Real.log t + 1)| ≤
        C * t ^ (-(1 / 4 : ℝ)) := by
    refine ⟨1, fun t ht => ?_⟩
    have : 0 ≤ t ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
    simp only [one_mul]
    rw [show Real.log t + 1 + t ^ (-(1 / 4 : ℝ)) - (Real.log t + 1) = t ^ (-(1 / 4 : ℝ)) by ring,
      abs_of_nonneg this]
  obtain ⟨K, hK⟩ := (h 1 1 one_pos one_pos _ hint hbd).bound
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hK
  obtain ⟨M, hM⟩ := exists_nat_gt (max N 4 + 64 * |K| + 64)
  have hM1 : (64 : ℝ) < M := by
    have := le_max_right N 4
    have := abs_nonneg K
    linarith
  have hMpos : (0 : ℝ) < M := by linarith
  have hxM : (M : ℝ) ≤ (M : ℝ) ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
  have hNx : N ≤ (M : ℝ) ^ 8 := by
    have := le_max_left N 4
    have := abs_nonneg K
    linarith
  have h1 := hN _ hNx
  have h2 := low ((M : ℝ) ^ 8) (by linarith)
  have hlog : Real.log ((M : ℝ) ^ 8) ≤ 8 * M := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos hMpos
    push_cast
    linarith
  have hlog0 : 0 ≤ Real.log ((M : ℝ) ^ 8) := Real.log_nonneg (by linarith)
  have hr : ((M : ℝ) ^ 8) ^ (-(1 / 4 : ℝ)) = 1 / (M : ℝ) ^ 2 := by
    rw [show ((M : ℝ) ^ 8) = (M : ℝ) ^ ((8 : ℕ) : ℝ) by norm_cast, ← Real.rpow_mul hMpos.le,
      show ((8 : ℕ) : ℝ) * (-(1 / 4 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hMpos.le,
      Real.rpow_natCast, one_div]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hr, abs_of_nonneg (show (0 : ℝ) ≤ 1 / (M : ℝ) ^ 2 by positivity)] at h1
  have h3 := le_trans h2 (le_trans (le_abs_self _) h1)
  have hK0 : 0 ≤ K := by
    by_contra hneg
    push_neg at hneg
    have : K * (1 / (M : ℝ) ^ 2) < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
    have : 0 < 1 / (8 * (1 + Real.log ((M : ℝ) ^ 8))) := by positivity
    linarith
  rw [div_le_iff₀ (by positivity)] at h3
  have h4 : 1 ≤ K * (8 * (1 + 8 * M)) / (M : ℝ) ^ 2 := by
    calc (1 : ℝ) ≤ K * (1 / (M : ℝ) ^ 2) * (8 * (1 + Real.log ((M : ℝ) ^ 8))) := h3
      _ ≤ K * (1 / (M : ℝ) ^ 2) * (8 * (1 + 8 * M)) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = K * (8 * (1 + 8 * M)) / (M : ℝ) ^ 2 := by ring
  rw [le_div_iff₀ (by positivity)] at h4
  have hKabs : |K| = K := abs_of_nonneg hK0
  rw [hKabs] at hM
  have hM' : 64 * K + 64 < (M : ℝ) := by
    have := le_max_right N 4
    linarith
  have := mul_lt_mul_of_pos_left hM' hMpos
  nlinarith
