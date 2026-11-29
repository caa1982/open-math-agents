import OMAStatements.S_mo_68190
import Mathlib

open OMA.S_mo_68190
open MeasureTheory

lemma keyL {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ m₀) (A E : Set Ω) (hE : MeasurableSet[m₀] E) :
    (∫ x, eventIndicator E x * (μ[eventIndicator A | m]) x ∂μ) =
      ∫ x, (μ[eventIndicator E | m]) x * (μ[eventIndicator A | m]) x ∂μ := by
  have iE : Integrable (eventIndicator E) μ := (integrable_const (1:ℝ)).indicator hE
  have ig : Integrable (μ[eventIndicator A | m]) μ := integrable_condExp
  have e : eventIndicator E * μ[eventIndicator A | m] = E.indicator (μ[eventIndicator A | m]) := by
    funext x
    simp only [eventIndicator, Pi.mul_apply, Set.indicator]
    split_ifs <;> simp
  have ifg : Integrable (eventIndicator E * μ[eventIndicator A | m]) μ := by
    rw [e]; exact ig.indicator hE
  have h := condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp ifg iE
  calc (∫ x, eventIndicator E x * (μ[eventIndicator A | m]) x ∂μ)
      = ∫ x, (eventIndicator E * μ[eventIndicator A | m]) x ∂μ := rfl
    _ = ∫ x, (μ[eventIndicator E * μ[eventIndicator A | m] | m]) x ∂μ := (integral_condExp hm).symm
    _ = ∫ x, (μ[eventIndicator E | m] * μ[eventIndicator A | m]) x ∂μ := integral_congr_ae h
    _ = _ := rfl

theorem OMA.solution : type_of% @OMA.S_mo_68190.main := by
  intro Ω m₀ μ _ m hm A E hA hE
  refine ⟨@keyL Ω m₀ μ _ m hm A E hE, ?_⟩
  rw [@keyL Ω m₀ μ _ m hm A E hE, @keyL Ω m₀ μ _ m hm E A hA]
  congr 1
  funext x
  ring
