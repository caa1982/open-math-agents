import OMAStatements.S_mo_51281
import Mathlib

open OMA.S_mo_51281

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_51281.main := by
  intro Ω m0 μ _ R hR hint s hs
  simp only
  set m : MeasurableSpace Ω := MeasurableSpace.comap R inferInstance with hmdef
  have hm : m ≤ m0 := hR.comap_le
  set Z := ∫ x, Real.exp (-R x) ∂μ with hZ
  set w : Ω → ℝ := fun x => Real.exp (-R x) / Z with hwdef
  set f : Ω → ℝ := s.indicator (fun _ => (1 : ℝ)) with hfdef
  have hwm : StronglyMeasurable[m] w := by
    have h1 : Measurable (fun r : ℝ => Real.exp (-r) / Z) := by fun_prop
    exact (h1.comp (comap_measurable R)).stronglyMeasurable
  have hf : Integrable f μ := (integrable_const (1 : ℝ)).indicator hs
  have hwf : Integrable (w * f) μ := by
    have : w * f = s.indicator w := by
      funext x
      simp only [Pi.mul_apply, hfdef]
      by_cases hx : x ∈ s <;> simp [hx]
    rw [this]
    exact (hint.div_const Z).indicator hs
  haveI : SigmaFinite (μ.trim hm) := inferInstance
  have lhs : ((μ.tilted (fun x => -R x)) s).toReal = ∫ x, w x * f x ∂μ := by
    rw [← measureReal_def, ← integral_indicator_one hs, integral_tilted]
    rfl
  rw [lhs, integral_tilted]
  simp only [smul_eq_mul]
  have h2 := condExp_mul_of_stronglyMeasurable_left hwm hwf hf
  calc ∫ x, w x * f x ∂μ = ∫ x, (μ[w * f | m]) x ∂μ := (integral_condExp hm).symm
    _ = ∫ x, w x * (μ[f | m]) x ∂μ := integral_congr_ae h2
