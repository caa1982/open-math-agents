import OMAStatements.S_mo_445399
import Mathlib

open OMA.S_mo_445399

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_445399.main := by
  intro a ξ
  have h : (∫ x : ℝ, Complex.exp (-((ξ * x : ℝ) : ℂ) * Complex.I) ∂Measure.dirac a) =
      Complex.exp (-((ξ * a : ℝ) : ℂ) * Complex.I) := integral_dirac _ a
  refine ⟨h, ?_⟩
  rw [h, ← Complex.ofReal_neg]
  exact Complex.norm_exp_ofReal_mul_I _
