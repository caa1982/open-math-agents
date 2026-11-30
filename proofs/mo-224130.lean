import OMAStatements.S_mo_224130
import Mathlib

open OMA.S_mo_224130
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace HV27Q

lemma cont (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Continuous (cdf μ) := by
  rw [continuous_iff_continuousAt]; intro a
  have hm : Monotone (cdf μ) := monotone_cdf μ
  have h2 := (cdf μ).measure_singleton a
  rw [measure_cdf, measure_singleton a] at h2
  have h3 : cdf μ a - Function.leftLim (cdf μ) a ≤ 0 := ENNReal.ofReal_eq_zero.1 h2.symm
  have h4 : Function.leftLim (cdf μ) a ≤ cdf μ a := hm.leftLim_le le_rfl
  have hl : ContinuousWithinAt (cdf μ) (Iio a) a :=
    (hm.continuousWithinAt_Iio_iff_leftLim_eq).2 (by linarith)
  have hr : ContinuousWithinAt (cdf μ) (Ici a) a := (cdf μ).right_continuous a
  exact continuousAt_iff_continuous_left_right.2 ⟨continuousWithinAt_Iio_iff_Iic.1 hl, hr⟩

noncomputable def Q (μ : Measure ℝ) (y : ℝ) : ℝ := sInf {x | y ≤ cdf μ x}

noncomputable def G (μ : Measure ℝ) (y : ℝ) : ℝ := if y ∈ Ioo (0:ℝ) 1 then Q μ y else 0

lemma bdd (μ : Measure ℝ) [IsProbabilityMeasure μ] {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    BddBelow {x | y ≤ cdf μ x} ∧ ({x | y ≤ cdf μ x}).Nonempty := by
  constructor
  · obtain ⟨x0, hx0⟩ := Filter.eventually_atBot.1
      ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hy.1))
    refine ⟨x0, fun x hx => ?_⟩
    by_contra h; push Not at h
    have := hx0 x h.le
    simp only [mem_setOf_eq] at hx
    linarith
  · obtain ⟨x1, hx1⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hy.2)).exists
    exact ⟨x1, hx1.le⟩

lemma galois (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] {y : ℝ}
    (hy : y ∈ Ioo (0:ℝ) 1) (x : ℝ) : Q μ y ≤ x ↔ y ≤ cdf μ x := by
  obtain ⟨hb, hn⟩ := bdd μ hy
  constructor
  · intro h
    have hc : IsClosed {x | y ≤ cdf μ x} := isClosed_le continuous_const (cont μ)
    have hmem : Q μ y ∈ {x | y ≤ cdf μ x} := hc.csInf_mem hn hb
    exact le_trans hmem (monotone_cdf μ h)
  · intro h; exact csInf_le hb h

lemma FQ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] {y : ℝ}
    (hy : y ∈ Ioo (0:ℝ) 1) : cdf μ (Q μ y) = y := by
  apply le_antisymm
  · by_contra h; push Not at h
    have hev : ∀ᶠ z in 𝓝 (Q μ y), y < cdf μ z := (cont μ).continuousAt.eventually (lt_mem_nhds h)
    obtain ⟨z, hz1, hz2⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Iio (Q μ y)))).exists
    have := (galois μ hy z).2 hz1.le
    exact absurd hz2 (not_lt.2 this)
  · exact (galois μ hy _).1 le_rfl

lemma measG (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Measurable (G μ) := by
  apply measurable_of_Iic
  intro x
  have : G μ ⁻¹' Iic x = (Ioo 0 1 ∩ Iic (cdf μ x)) ∪ ((Ioo 0 1)ᶜ ∩ {_y | (0:ℝ) ≤ x}) := by
    ext y
    by_cases hy : y ∈ Ioo (0:ℝ) 1
    · simp only [G, if_pos hy, mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff,
        mem_setOf_eq, galois μ hy x]
      tauto
    · simp only [G, if_neg hy, mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff,
        mem_setOf_eq]
      tauto
  rw [this]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union
    (measurableSet_Ioo.compl.inter (MeasurableSet.const _))

lemma mapG (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    (volume.restrict (Icc (0:ℝ) 1)).map (G μ) = μ := by
  refine (Measure.ext_of_Iic μ _ fun x => ?_).symm
  rw [Measure.map_apply (measG μ) measurableSet_Iic, Measure.restrict_apply' measurableSet_Icc,
    ← ofReal_cdf]
  have hc0 : 0 ≤ cdf μ x := cdf_nonneg μ x
  have hc1 : cdf μ x ≤ 1 := cdf_le_one μ x
  apply le_antisymm
  · calc ENNReal.ofReal (cdf μ x) = volume (Ioo 0 (cdf μ x)) := by simp
      _ ≤ _ := measure_mono ?_
    intro y hy
    have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1, lt_of_lt_of_le hy.2 hc1⟩
    refine ⟨?_, hy.1.le, hy'.2.le⟩
    simp only [mem_preimage, mem_Iic, G, if_pos hy']
    exact (galois μ hy' x).2 hy.2.le
  · calc volume (G μ ⁻¹' Iic x ∩ Icc 0 1) ≤ volume (Icc 0 (cdf μ x) ∪ {1}) := measure_mono ?_
      _ ≤ volume (Icc 0 (cdf μ x)) + volume ({1} : Set ℝ) := measure_union_le _ _
      _ = ENNReal.ofReal (cdf μ x) := by simp
    rintro y ⟨hy1, hy2⟩
    by_cases hy : y ∈ Ioo (0:ℝ) 1
    · left
      simp only [mem_preimage, mem_Iic, G, if_pos hy] at hy1
      exact ⟨hy2.1, (galois μ hy x).1 hy1⟩
    · rcases eq_or_lt_of_le hy2.1 with h | h
      · left; exact ⟨hy2.1, h ▸ hc0⟩
      · right
        have : ¬ y < 1 := fun h' => hy ⟨h, h'⟩
        exact le_antisymm hy2.2 (not_lt.1 this)

lemma ae_id_of_map (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℝ → ℝ) (hm : Measurable h)
    (hmap : μ.map h = μ) (hle : ∀ᵐ x ∂μ, h x ≤ x) : ∀ᵐ x ∂μ, h x = x := by
  have key : ∀ q : ℚ, ∀ᵐ x ∂μ, h x ≤ q → x ≤ q := by
    intro q
    have hA : MeasurableSet (h ⁻¹' Iic (q:ℝ)) := hm measurableSet_Iic
    have hAB : μ (h ⁻¹' Iic (q:ℝ)) = μ (Iic (q:ℝ)) := by
      rw [← Measure.map_apply hm measurableSet_Iic, hmap]
    have hBA : μ (Iic (q:ℝ) \ h ⁻¹' Iic (q:ℝ)) = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 hle)
      intro x hx
      simp only [mem_diff, mem_Iic, mem_preimage] at hx
      simp only [mem_setOf_eq]
      intro h1; exact hx.2 (le_trans h1 hx.1)
    have hAB' : μ (h ⁻¹' Iic (q:ℝ) \ Iic (q:ℝ)) = 0 := by
      have e1 := measure_inter_add_diff (μ := μ) (h ⁻¹' Iic (q:ℝ)) (measurableSet_Iic (a := (q:ℝ)))
      have e2 := measure_inter_add_diff (μ := μ) (Iic (q:ℝ)) hA
      rw [hBA, add_zero, inter_comm] at e2
      rw [e2, hAB] at e1
      exact (ENNReal.add_right_inj (measure_ne_top μ _)).1 (e1.trans (add_zero _).symm)
    rw [ae_iff]
    refine measure_mono_null ?_ hAB'
    intro x hx
    have hx' := Classical.not_imp.1 hx
    exact ⟨hx'.1, hx'.2⟩
  have key' : ∀ᵐ x ∂μ, ∀ q : ℚ, h x ≤ q → x ≤ q := ae_all_iff.2 key
  filter_upwards [hle, key'] with x h1 h2
  apply le_antisymm h1
  by_contra hc; push Not at hc
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hc
  exact absurd (h2 q hq1.le) (not_le.2 hq2)

end HV27Q

open HV27Q in
theorem OMA.solution : type_of% @OMA.S_mo_224130.main := by
  intro μ _ _
  have hF : Measurable (cdf μ) := (monotone_cdf μ).measurable
  have hG := measG μ
  have hIoo : ∀ᵐ y ∂(volume.restrict (Icc (0:ℝ) 1)), y ∈ Ioo (0:ℝ) 1 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hGF : ∀ᵐ y ∂(volume.restrict (Icc (0:ℝ) 1)), cdf μ (G μ y) = y := by
    filter_upwards [hIoo] with y hy
    simp only [G, if_pos hy]
    exact FQ μ hy
  have hmapF : μ.map (cdf μ) = volume.restrict (Icc (0:ℝ) 1) := by
    have e : μ.map (cdf μ) = ((volume.restrict (Icc (0:ℝ) 1)).map (G μ)).map (cdf μ) := by
      rw [mapG μ]
    have hGF' : (cdf μ ∘ G μ) =ᵐ[volume.restrict (Icc (0:ℝ) 1)] id := hGF
    rw [e, Measure.map_map hF hG, Measure.map_congr hGF']
    exact Measure.map_id
  have hFI : ∀ᵐ x ∂μ, cdf μ x ∈ Ioo (0:ℝ) 1 := by
    rw [← hmapF] at hIoo
    exact ae_of_ae_map hF.aemeasurable hIoo
  have hGFx : ∀ᵐ x ∂μ, G μ (cdf μ x) = x := by
    refine ae_id_of_map μ (G μ ∘ cdf μ) (hG.comp hF) ?_ ?_
    · rw [← Measure.map_map hG hF, hmapF, mapG μ]
    · filter_upwards [hFI] with x hx
      simp only [Function.comp, G, if_pos hx]
      exact (galois μ hx x).2 le_rfl
  exact ⟨cdf μ, G μ, hF, hG, hmapF, mapG μ, hGFx, hGF⟩
