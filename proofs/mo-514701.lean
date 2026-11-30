import OMAStatements.S_mo_514701
import Mathlib

open OMA.S_mo_514701
open MeasureTheory Set Filter Topology
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_514701.main := by
  rintro ⟨μ, hμ, hA⟩
  let A : ℕ → Set UnitCube := fun n => {x | (1 / 2 : ℝ) ≤ x.val n}
  let Bs : ℕ → Set UnitCube := fun N => ⋃ n, ⋃ (_ : N ≤ n), A n
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_le measurable_const ((measurable_pi_apply n).comp measurable_subtype_coe)
  have hBm : ∀ N, MeasurableSet (Bs N) := fun N =>
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hAm n
  have hanti : Antitone Bs := by
    intro N M hNM x hx
    simp only [Bs, Set.mem_iUnion] at hx ⊢
    obtain ⟨n, hn, hx⟩ := hx
    exact ⟨n, hNM.trans hn, hx⟩
  have hempty : (⋂ N, Bs N) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Bs, Set.mem_iUnion, A, Set.mem_setOf_eq,
      Set.mem_empty_iff_false, iff_false]
    intro h
    have ht := x.2.1.tendsto_atTop_zero
    have hev := ht.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1 / 4))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    obtain ⟨n, hn, hxn⟩ := h N
    have := hN n hn
    nlinarith
  have hT := tendsto_measure_iInter_atTop (μ := μ) (fun N => (hBm N).nullMeasurableSet) hanti
    ⟨0, measure_ne_top μ _⟩
  rw [hempty, measure_empty] at hT
  have hge : ∀ N, (1 / 2 : ℝ≥0∞) ≤ μ (Bs N) := fun N =>
    (hA N).symm.le.trans (measure_mono (fun x hx => Set.mem_iUnion₂.2 ⟨N, le_rfl, hx⟩))
  have : (1 / 2 : ℝ≥0∞) ≤ 0 := ge_of_tendsto hT (Eventually.of_forall hge)
  norm_num at this
