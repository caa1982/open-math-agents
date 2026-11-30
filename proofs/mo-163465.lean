import OMAStatements.S_mo_163465
import Mathlib

open OMA.S_mo_163465
open MeasureTheory

lemma sqInt (P : Measure ℝ) [IsProbabilityMeasure P] (h1 : Integrable (fun x : ℝ => x) P)
    (h2 : Integrable (fun x : ℝ => x^2) P) (c : ℝ) : Integrable (fun x : ℝ => (x - c)^2) P := by
  have := (h2.sub (h1.const_mul (2*c))).add (integrable_const (c^2))
  refine this.congr ?_
  filter_upwards with x
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_163465.main := by
  intro P _ hpos h1 h2 hm t ht
  have hS : (∫ x in Set.Ici t, x ∂P) = ∫ x, (Set.Ici t).indicator (fun x => x) x ∂P :=
    (integral_indicator measurableSet_Ici).symm
  have hI : Integrable ((Set.Ici t).indicator (fun x : ℝ => x)) P := h1.indicator measurableSet_Ici
  have hmpos : 0 < mean P := hm
  refine ⟨?_, ?_, ?_⟩
  · have h0 : 0 ≤ ∫ x in Set.Ici t, x ∂P :=
      setIntegral_nonneg measurableSet_Ici (fun x hx => le_trans ht hx)
    have hle : (∫ x in Set.Ici t, x ∂P) ≤ mean P := by
      unfold mean
      exact setIntegral_le_integral h1 hpos
    unfold tailShare
    exact ⟨div_nonneg h0 hmpos.le, (div_le_one hmpos).mpr hle⟩
  · intro a ha hat
    have hta : 0 < (t - a)^2 := by nlinarith
    have hne : t - a ≠ 0 := sub_ne_zero.mpr hat.ne'
    have key : (∫ x in Set.Ici t, x ∂P) ≤ t / (t - a)^2 * secondAbout P a := by
      rw [hS, secondAbout, ← integral_const_mul]
      apply integral_mono_ae hI ((sqInt P h1 h2 a).const_mul _)
      filter_upwards [hpos] with x hx
      by_cases hxt : x ∈ Set.Ici t
      · rw [Set.indicator_of_mem hxt]
        have hxt' : t ≤ x := hxt
        rw [div_mul_eq_mul_div, le_div_iff₀ hta]
        nlinarith [mul_nonneg (sub_nonneg.mpr hxt') (show 0 ≤ t * x - a^2 by nlinarith)]
      · rw [Set.indicator_of_notMem hxt]
        positivity
    unfold tailShare
    rw [div_le_div_iff₀ hmpos (by positivity)]
    have := mul_le_mul_of_nonneg_right key hmpos.le
    calc (∫ x in Set.Ici t, x ∂P) * ((t - a) ^ 2 * mean P)
        = ((∫ x in Set.Ici t, x ∂P) * mean P) * (t - a) ^ 2 := by ring
      _ ≤ (t / (t - a) ^ 2 * secondAbout P a * mean P) * (t - a) ^ 2 :=
          mul_le_mul_of_nonneg_right this hta.le
      _ = t * secondAbout P a * mean P := by field_simp <;> ring
  · intro b hb
    have hbt : 0 < (b - t)^2 := by nlinarith
    have hne2 : b - t ≠ 0 := sub_ne_zero.mpr hb.ne'
    have key : mean P ≤ (∫ x in Set.Ici t, x ∂P) + t / (b - t)^2 * secondAbout P b := by
      rw [hS, secondAbout, ← integral_const_mul, mean, ← integral_add hI ((sqInt P h1 h2 b).const_mul _)]
      apply integral_mono_ae h1 (hI.add ((sqInt P h1 h2 b).const_mul _))
      filter_upwards [hpos] with x hx
      have hq : 0 ≤ t / (b - t)^2 * (x - b)^2 := by positivity
      simp only [Pi.add_apply]
      by_cases hxt : x ∈ Set.Ici t
      · rw [Set.indicator_of_mem hxt]; linarith
      · rw [Set.indicator_of_notMem hxt]
        have hxt' : x < t := not_le.mp hxt
        have h3 : (b - t)^2 ≤ (x - b)^2 := by nlinarith
        have h4 : t ≤ t / (b - t)^2 * (x - b)^2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hbt]
          exact mul_le_mul_of_nonneg_left h3 ht
        linarith
    unfold tailShare
    rw [sub_le_iff_le_add]
    have e : t * secondAbout P b / ((b - t) ^ 2 * mean P) =
        (t / (b - t)^2 * secondAbout P b) / mean P := by field_simp <;> ring
    rw [e, ← add_div, le_div_iff₀ hmpos, one_mul]
    linarith
