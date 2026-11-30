import OMAStatements.S_mo_270722
import Mathlib

open OMA.S_mo_270722

theorem OMA.solution : type_of% @OMA.S_mo_270722.main := by
  intro μ _ g h
  have hg : Measurable g := measurable_of_countable g
  have hS : MeasurableSet ({g false, g true} : Set ℝ) := (Set.toFinite _).measurableSet
  have h1 : MeasureTheory.Measure.map g μ {g false, g true} = 1 := by
    rw [MeasureTheory.Measure.map_apply hg hS]
    have : g ⁻¹' {g false, g true} = Set.univ := by
      ext b; cases b <;> simp
    rw [this, MeasureTheory.measure_univ]
  have h2 : ProbabilityTheory.gaussianReal 0 1 {g false, g true} = 0 :=
    ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero
      ((Set.toFinite _).measure_zero _)
  rw [h] at h1
  rw [h1] at h2
  exact one_ne_zero h2
