import OMAStatements.S_mo_488516
import Mathlib

open OMA.S_mo_488516
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_488516.main := by
  intro f μ k
  have part1 : ∀ s > 0, scaledMoment f μ s k = s ^ k * referenceMoment f k := by
    intro s hs
    have hs0 : s ≠ 0 := hs.ne'
    unfold scaledMoment referenceMoment
    have h1 := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun x => x ^ k * (s⁻¹ * f (x / s))) μ
    rw [h1]
    have hpt : (fun x : ℝ => x ^ k * (s⁻¹ * f (x / s))) =
        fun x => (s ^ k * s⁻¹) * ((x / s) ^ k * f (x / s)) := by
      funext x; rw [div_pow]; field_simp
    rw [hpt, integral_const_mul]
    have h3 := Measure.integral_comp_div (fun y => y ^ k * f y) s
    rw [h3, abs_of_pos hs]
    try simp only [smul_eq_mul]
    field_simp
  refine ⟨part1, fun scale hsc han => ?_⟩
  refine ⟨fun t => scale t ^ k * referenceMoment f k, han.mul analyticAt_const, fun t ht => ?_⟩
  rw [part1 _ (hsc t ht)]
