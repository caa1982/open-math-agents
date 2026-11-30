import OMAStatements.S_mo_41792
import Mathlib

open OMA.S_mo_41792
open MeasureTheory Set

theorem hv_dens (a b c : ℝ) (ha : 0 ≤ a) (hab : a < b) (hc : 0 ≤ c) (h1 : c * (b - a) = 1) :
    Density (Set.indicator (Icc a b) (fun _ => c)) := by
  have key : ∀ φ : ℝ → ℝ, Continuous φ → Integrable (Set.indicator (Icc a b) φ) :=
    fun φ hφ => (hφ.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine ⟨fun x => Set.indicator_nonneg (fun _ _ => hc) x, fun x hx => ?_, key _ continuous_const,
    ?_, ?_, ?_⟩
  · exact Set.indicator_of_notMem (fun h => by linarith [h.1]) _
  · rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le hab.le, smul_eq_mul]
    linarith
  · have : (fun x => x * Set.indicator (Icc a b) (fun _ => c) x) =
        Set.indicator (Icc a b) (fun x => x * c) := by
      funext x; by_cases h : x ∈ Icc a b <;> simp [h]
    rw [this]; exact key _ (by fun_prop)
  · have : (fun x => x ^ 2 * Set.indicator (Icc a b) (fun _ => c) x) =
        Set.indicator (Icc a b) (fun x => x ^ 2 * c) := by
      funext x; by_cases h : x ∈ Icc a b <;> simp [h]
    rw [this]; exact key _ (by fun_prop)

theorem OMA.solution : type_of% @OMA.S_mo_41792.main := by
  refine ⟨⟨Set.indicator (Icc 0 1) (fun _ => 1), Set.indicator (Icc 2 3) (fun _ => 1),
    Set.indicator (Icc 2 4) (fun _ => 1/2), hv_dens 0 1 1 le_rfl one_pos zero_le_one (by norm_num),
    hv_dens 2 3 1 (by norm_num) (by norm_num) zero_le_one (by norm_num),
    hv_dens 2 4 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩, ?_⟩
  · intro x hx
    have h4 : x ∈ Icc (2:ℝ) 4 := ⟨hx.1, by linarith [hx.2]⟩
    simp [Set.indicator_of_mem hx, Set.indicator_of_mem h4]
  · have hz : ∀ (c d : ℝ), ∀ t ≥ (0:ℝ),
        transform (Set.indicator (Icc 0 1) (fun _ => 1)) (Set.indicator (Icc 2 d) (fun _ => c)) t
          = 0 := by
      intro c d t ht
      unfold transform
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
      intro x hx
      rw [uIcc_of_le ht] at hx
      by_cases h2 : x < 2
      · simp [Set.indicator_of_notMem (show x ∉ Icc 2 d from fun h => by linarith [h.1])]
      · have : 2 * t - x ∉ Icc (0:ℝ) 1 := fun h => by linarith [h.2, hx.2]
        simp [Set.indicator_of_notMem this]
    intro t ht
    exact ⟨hz 1 3 t ht, hz (1/2) 4 t ht⟩
  · intro g hg t ht
    have hc : Continuous (fun x => Real.exp x * g x) := by fun_prop
    have hD := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simp only [mem_Ioi] at hs
    unfold transform
    rw [intervalIntegral.integral_congr (g := fun x => Real.exp (-(2 * s)) * (Real.exp x * g x)),
      intervalIntegral.integral_const_mul, ← mul_assoc, ← Real.exp_add]
    · simp
    · intro x hx
      rw [uIcc_of_le hs.le] at hx
      have : 0 ≤ 2 * s - x := by linarith [hx.2]
      simp only [exponentialKernel, if_pos this]
      rw [show -(2 * s - x) = -(2 * s) + x by ring, Real.exp_add]
      ring
