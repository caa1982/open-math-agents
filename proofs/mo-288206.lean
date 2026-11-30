import OMAStatements.S_mo_288206
import Mathlib

open OMA.S_mo_288206

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_288206.main := by
  refine ⟨?_, ?_⟩
  · rw [gaussianReal_map_neg, neg_zero]
  · intro h
    have h1 := congrArg (fun μ : Measure ℝ => μ (Set.Ioi 0)) h
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioi,
      Measure.map_apply (by fun_prop) measurableSet_Ioi] at h1
    have p1 : (fun z : ℝ => z * z) ⁻¹' Set.Ioi 0 = {0}ᶜ := by
      ext z
      simp [mul_self_pos]
    have p2 : (fun z : ℝ => z * -z) ⁻¹' Set.Ioi 0 = ∅ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_lt]
      nlinarith [mul_self_nonneg z]
    have h0 : gaussianReal 0 1 {0} = 0 :=
      gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton
    rw [p1, p2, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), h0,
      measure_empty, measure_univ] at h1
    simp at h1
