import OMAStatements.S_mo_482853
import Mathlib

open OMA.S_mo_482853

open MeasureTheory Filter Topology

/-- A convex compact set carrying an absolutely continuous probability measure has nonempty interior. -/
theorem hv_int_nonempty (E : Set Plane) (hcv : Convex ℝ E) (ν : Measure Plane)
    [IsProbabilityMeasure ν] (hE : ν Eᶜ = 0) (hac : ν ≪ volume) : (interior E).Nonempty := by
  by_contra h
  have hspan : affineSpan ℝ E ≠ ⊤ := by
    intro h2; exact h ((hcv.interior_nonempty_iff_affineSpan_eq_top).2 h2)
  have h0 : volume (affineSpan ℝ E : Set Plane) = 0 :=
    Measure.addHaar_affineSubspace volume _ hspan
  have h1 : ν (affineSpan ℝ E : Set Plane) = 0 := hac h0
  have h2 : ν E = 0 := measure_mono_null (subset_affineSpan ℝ E) h1
  have h3 : ν (E ∪ Eᶜ) = 0 := measure_union_null h2 hE
  rw [Set.union_compl_self, measure_univ] at h3
  exact one_ne_zero h3

theorem hv_convex (f : Plane →L[ℝ] ℝ) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun y => max (f y - c) 0) := by
  refine ⟨convex_univ, fun y _ z _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, map_add, map_smul]
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (f y - c) 0) ha
  have h2 := mul_le_mul_of_nonneg_left (le_max_left (f z - c) 0) hb
  have h3 := mul_nonneg ha (le_max_right (f y - c) 0)
  have h4 := mul_nonneg hb (le_max_right (f z - c) 0)
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  apply max_le <;> nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_482853.main := by
  intro E hcpt hcv n p hp hsum ν hprob hE hac X hX hord i
  by_contra hxi
  have hne := hv_int_nonempty E hcv ν hE hac
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hcv.interior isOpen_interior hxi
  set x := X i
  -- f ≤ f x on E
  have hcl : closure (interior E) = closure E :=
    hcv.closure_interior_eq_closure_of_nonempty_interior hne
  have hfE : ∀ y ∈ E, f y ≤ f x := by
    intro y hy
    have hy' : y ∈ closure (interior E) := by rw [hcl]; exact subset_closure hy
    have hc : IsClosed {z : Plane | f z ≤ f x} := isClosed_le f.continuous continuous_const
    exact (hc.closure_subset_iff.2 (fun z hz => (hf z hz).le)) hy'
  -- the hyperplane is null
  obtain ⟨a, ha⟩ := hne
  have hH : ν {y | f x ≤ f y} = 0 := by
    let H : AffineSubspace ℝ Plane := AffineSubspace.mk' x (LinearMap.ker f.toLinearMap)
    have hHt : H ≠ ⊤ := by
      intro h
      have : a ∈ H := by rw [h]; exact AffineSubspace.mem_top ℝ Plane a
      rw [AffineSubspace.mem_mk'] at this
      have h' : f (a - x) = 0 := this
      rw [map_sub] at h'
      have := hf a ha
      linarith
    have h0 : volume (H : Set Plane) = 0 := Measure.addHaar_affineSubspace volume _ hHt
    have h1 : ν (H : Set Plane) = 0 := hac h0
    refine measure_mono_null (t := (H : Set Plane) ∪ Eᶜ) ?_ (measure_union_null h1 hE)
    intro y hy
    by_cases hyE : y ∈ E
    · left
      have : f y = f x := le_antisymm (hfE y hyE) hy
      show y ∈ H
      rw [AffineSubspace.mem_mk']
      show f (y - x) = 0
      rw [map_sub, this, sub_self]
    · right; exact hyE
  -- continuity from above
  let S : ℕ → Set Plane := fun k => {y | f x - 1 / ((k : ℝ) + 1) < f y}
  have hSm : ∀ k, MeasurableSet (S k) := fun k =>
    measurableSet_lt measurable_const f.continuous.measurable
  have hanti : Antitone S := by
    intro k l hkl y hy
    simp only [S, Set.mem_setOf_eq] at hy ⊢
    have : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hkl 1
    linarith
  have hinter : (⋂ k, S k) = {y | f x ≤ f y} := by
    ext y
    simp only [S, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · intro h
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      have := h k
      linarith
    · intro h k
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun k => (hSm k).nullMeasurableSet) hanti
    ⟨0, measure_ne_top ν _⟩
  rw [hinter, hH] at ht
  have hpi : (0 : ENNReal) < ENNReal.ofReal (p i) := ENNReal.ofReal_pos.2 (hp i)
  obtain ⟨k, hk⟩ := ((ht.eventually (gt_mem_nhds hpi))).exists
  have hk' : ν.real (S k) < p i := by
    have := ENNReal.toReal_lt_of_lt_ofReal hk
    exact this
  set ε : ℝ := 1 / ((k : ℝ) + 1) with hε
  have hεpos : 0 < ε := by positivity
  have hφ := hord (fun y => max (f y - (f x - ε)) 0) (hv_convex f (f x - ε))
  -- lower bound
  have hlow : p i * ε ≤ ∑ j, p j * max (f (X j) - (f x - ε)) 0 := by
    have hsingle := Finset.single_le_sum (f := fun j => p j * max (f (X j) - (f x - ε)) 0)
      (fun j _ => mul_nonneg (hp j).le (le_max_right _ _)) (Finset.mem_univ i)
    have : max (f (X i) - (f x - ε)) 0 = ε := by
      rw [max_eq_left] <;> simp [x] <;> linarith
    simp only [this] at hsingle
    exact hsingle
  -- upper bound
  have hup : ∫ y, max (f y - (f x - ε)) 0 ∂ν ≤ ν.real (S k) * ε := by
    have hae : ∀ᵐ y ∂ν, y ∈ E := by
      rw [ae_iff]; exact hE
    calc ∫ y, max (f y - (f x - ε)) 0 ∂ν ≤ ∫ y, (S k).indicator (fun _ => ε) y ∂ν := by
          apply integral_mono_of_nonneg
          · exact Eventually.of_forall (fun y => le_max_right _ _)
          · exact (integrable_const ε).indicator (hSm k)
          · filter_upwards [hae] with y hy
            have h1 := hfE y hy
            by_cases hyS : y ∈ S k
            · rw [Set.indicator_of_mem hyS]
              apply max_le <;> linarith
            · rw [Set.indicator_of_notMem hyS]
              simp only [S, Set.mem_setOf_eq, not_lt] at hyS
              apply le_of_eq
              apply max_eq_right
              linarith
      _ = ν.real (S k) * ε := by
          rw [integral_indicator_const _ (hSm k), smul_eq_mul]
  linarith [mul_lt_mul_of_pos_right hk' hεpos]
