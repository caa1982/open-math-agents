import OMAStatements.S_mo_266771
import Mathlib

open OMA.S_mo_266771
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_266771.main := by
  intro Y t hY h1 h2
  have hA := Measure.sub_mem_nhds_zero_of_addHaar_pos volume (Y ∩ Set.Iio t)
    (hY.inter measurableSet_Iio) h1
  have hB := Measure.sub_mem_nhds_zero_of_addHaar_pos volume (Y ∩ Set.Ioi t)
    (hY.inter measurableSet_Ioi) h2
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hA hB)
  have hd := hball (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith)
  obtain ⟨⟨a2, ⟨ha2Y, ha2t⟩, a1, ⟨ha1Y, ha1t⟩, hda⟩, ⟨b2, ⟨hb2Y, hb2t⟩, b1, ⟨hb1Y, hb1t⟩, hdb⟩⟩ :=
    hd
  simp only [Set.mem_Iio, Set.mem_Ioi] at ha2t ha1t hb2t hb1t
  exact ⟨a1, ha1Y, a2, ha2Y, b1, hb1Y, b2, hb2Y, by linarith, by linarith, by linarith,
    by linarith⟩
