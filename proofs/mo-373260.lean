import OMAStatements.S_mo_373260
import Mathlib

open OMA.S_mo_373260
open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_373260.main := by
  intro X _ _ _ _ M
  constructor
  · intro hB
    apply IsSeqCompact.isCompact
    intro x hx
    letI : PseudoMetricSpace (ProbabilityMeasure X) :=
      TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
    have hy : ∀ n : ℕ, ∃ y ∈ M, dist (x n) y < 1 / ((n : ℝ) + 1) := fun n =>
      Metric.mem_closure_iff.1 (hx n) _ (by positivity)
    choose y hyM hyd using hy
    obtain ⟨ν, φ, hφ, hlim⟩ := hB y hyM
    have hd : Tendsto (fun n => dist ((y ∘ φ) n) ((x ∘ φ) n)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h0
      simp only [Function.comp_apply]
      rw [dist_comm]
      refine (hyd (φ n)).le.trans ?_
      have : (n : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφ.id_le n
      gcongr
    have hx' : Tendsto (x ∘ φ) atTop (𝓝 ν) := hlim.congr_dist hd
    refine ⟨ν, isClosed_closure.mem_of_tendsto hx' (Eventually.of_forall fun n => hx _), φ, hφ, hx'⟩
  · intro hK μ hμ
    obtain ⟨ν, -, φ, hφ, hlim⟩ := hK.tendsto_subseq (fun n => subset_closure (hμ n))
    exact ⟨ν, φ, hφ, hlim⟩
