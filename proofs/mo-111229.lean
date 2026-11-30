import OMAStatements.S_mo_111229
import Mathlib

open OMA.S_mo_111229

open MeasureTheory Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_111229.main := by
  intro Ω _ μ f g h
  filter_upwards [h] with x hx
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto (fun n => f n x) hx)
  exact ⟨C, fun n => by
    have := hC (f n x) ⟨n, rfl⟩
    rwa [Real.norm_eq_abs] at this⟩
