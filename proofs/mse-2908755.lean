import OMAStatements.S_mse_2908755
import Mathlib

open OMA.S_mse_2908755
open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mse_2908755.main := by
  intro p
  constructor
  · rintro ⟨μ, hμ, hp⟩
    rw [← hp]
    exact prob_le_one
  · intro hp
    have hmeas : MeasurableSet favorableCenters :=
      measurableSet_Icc.prod measurableSet_Icc
    have h1 : ((1 : ℝ), (1 : ℝ)) ∈ favorableCenters := by
      unfold favorableCenters
      constructor <;> constructor <;> norm_num
    have h0 : ((0 : ℝ), (0 : ℝ)) ∉ favorableCenters := by
      unfold favorableCenters
      intro h
      have := h.1.1
      norm_num at this
    refine ⟨p • Measure.dirac ((1 : ℝ), (1 : ℝ)) + (1 - p) • Measure.dirac ((0 : ℝ), (0 : ℝ)), ?_, ?_⟩
    · constructor
      simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact add_tsub_cancel_of_le hp
    · simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      rw [Measure.dirac_apply_of_mem h1, Measure.dirac_apply' _ hmeas,
        Set.indicator_of_notMem h0]
      simp
