import OMAStatements.S_mo_136541
import Mathlib

open OMA.S_mo_136541
open MeasureTheory

theorem ind_int {T : Type} [MeasurableSpace T] [MeasurableSingletonClass T] (μ : Measure T)
    [IsFiniteMeasure μ] (u : T) :
    Integrable (Set.indicator {u} (fun _ => (1 : ℝ))) μ :=
  (integrable_const (1 : ℝ)).indicator (measurableSet_singleton u)

theorem ind_integral {T : Type} [MeasurableSpace T] [MeasurableSingletonClass T] (μ : Measure T)
    (u : T) : ∫ x, Set.indicator {u} (fun _ => (1 : ℝ)) x ∂μ = μ.real {u} := by
  have := integral_indicator_one (μ := μ) (measurableSet_singleton u)
  simpa [Pi.one_def] using this

theorem test_fn {T : Type} [MeasurableSpace T] [MeasurableSingletonClass T] (μ : Measure T)
    [IsFiniteMeasure μ] (u v : T) (α β : ℝ) :
    Integrable (fun x => α * Set.indicator {u} (fun _ => (1 : ℝ)) x +
      β * Set.indicator {v} (fun _ => (1 : ℝ)) x) μ ∧
    ∫ x, (α * Set.indicator {u} (fun _ => (1 : ℝ)) x +
      β * Set.indicator {v} (fun _ => (1 : ℝ)) x) ∂μ = α * μ.real {u} + β * μ.real {v} := by
  have h1 := (ind_int μ u).const_mul α
  have h2 := (ind_int μ v).const_mul β
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, ind_integral, ind_integral]

theorem OMA.solution : type_of% @OMA.S_mo_136541.main := by
  intro S T P Q φ
  let mT : MeasurableSpace T := ⊤
  let mS : MeasurableSpace S := ⊤
  have hφ : Measurable φ := measurable_from_top
  have hsm : ∀ g : T → ℝ, ∀ μ : Measure T, AEStronglyMeasurable g μ := fun g μ =>
    (measurable_from_top (f := g)).aestronglyMeasurable
  -- pulling back along φ
  have pull : ∀ (s : S) (f : T → ℝ), locallyHarmonic (P s) s (f ∘ φ) ↔
      (Integrable f ((P s).map φ).toMeasure ∧ ∫ u, f u ∂((P s).map φ).toMeasure = f (φ s)) := by
    intro s f
    unfold locallyHarmonic
    rw [← PMF.toMeasure_map _ _ hφ, integrable_map_measure (hsm _ _) hφ.aemeasurable,
      integral_map hφ.aemeasurable (hsm _ _)]
    rfl
  constructor
  · intro H s
    set t := φ s
    set M := ((P s).map φ).toMeasure
    set Qm := (Q t).toMeasure
    -- the key relation from the test functions
    have key : ∀ u v : T, u ≠ t → v ≠ t → ∀ α β : ℝ, α * Qm.real {u} + β * Qm.real {v} = 0 →
        α * M.real {u} + β * M.real {v} = 0 := by
      intro u v hu hv α β h
      obtain ⟨hi, hint⟩ := test_fn Qm u v α β
      have hh : locallyHarmonic (Q t) t (fun x => α * Set.indicator {u} (fun _ => (1 : ℝ)) x +
          β * Set.indicator {v} (fun _ => (1 : ℝ)) x) := by
        refine ⟨hi, ?_⟩
        change ∫ x, _ ∂Qm = _
        rw [hint, h]
        simp [Set.indicator, hu.symm, hv.symm]
      have := (pull s _).mp (H s _ hh)
      obtain ⟨-, hint2⟩ := test_fn M u v α β
      rw [← hint2]
      rw [this.2]
      simp [Set.indicator, t, hu.symm, hv.symm]
    have hM : ∃ c : NNReal, ∀ u : T, u ≠ t → M {u} = (c : ENNReal) * Qm {u} := by
      by_cases hex : ∃ v, v ≠ t ∧ Qm.real {v} ≠ 0
      · obtain ⟨v, hv, hq⟩ := hex
        have hqpos : 0 < Qm.real {v} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hq)
        refine ⟨Real.toNNReal (M.real {v} / Qm.real {v}), ?_⟩
        intro u hu
        have := key u v hu hv (Qm.real {v}) (-Qm.real {u}) (by ring)
        have e : M.real {u} = M.real {v} / Qm.real {v} * Qm.real {u} := by
          field_simp
          linarith
        rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by finiteness)]
        rw [ENNReal.toReal_mul]
        simp only [measureReal_def] at e
        rw [ENNReal.coe_toReal, Real.coe_toNNReal _ (div_nonneg measureReal_nonneg hqpos.le)]
        simp only [measureReal_def]
        exact e
      · push Not at hex
        refine ⟨0, ?_⟩
        intro u hu
        have h0 := hex u hu
        have := key u u hu hu 1 0 (by rw [h0]; ring)
        simp only [one_mul, zero_mul, add_zero] at this
        simp only [ENNReal.coe_zero, zero_mul]
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at this
        exact this.resolve_right (measure_ne_top _ _)
    obtain ⟨c, hc⟩ := hM
    refine ⟨c, ?_⟩
    ext A hA
    rw [Measure.smul_apply, Measure.restrict_apply hA, Measure.restrict_apply hA, smul_eq_mul]
    rw [PMF.toMeasure_apply _ (hA.inter (measurableSet_singleton t).compl),
      PMF.toMeasure_apply _ (hA.inter (measurableSet_singleton t).compl), ← ENNReal.tsum_mul_left]
    congr 1
    funext x
    by_cases hx : x ∈ A ∩ {t}ᶜ
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have hxt : x ≠ t := by simpa using hx.2
      have := hc x hxt
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)] at this
      exact this
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  · intro H s f hf
    rw [pull]
    set t := φ s
    set M := ((P s).map φ).toMeasure
    set Qm := (Q t).toMeasure
    obtain ⟨c, hc⟩ := H s
    change Measure.restrict M {t}ᶜ = (c : ENNReal) • Measure.restrict Qm {t}ᶜ at hc
    obtain ⟨hfi, hfh⟩ := hf
    change Integrable f Qm at hfi
    change ∫ u, f u ∂Qm = f t at hfh
    have hts : MeasurableSet ({t} : Set T) := measurableSet_singleton t
    have hint : Integrable f M := by
      rw [← Measure.restrict_add_restrict_compl (μ := M) hts]
      refine Integrable.add_measure ?_ ?_
      · exact (integrableOn_singleton_iff).mpr (Or.inr (measure_lt_top _ _))
      · rw [hc]
        exact (hfi.restrict).smul_measure ENNReal.coe_ne_top
    refine ⟨hint, ?_⟩
    rw [← integral_add_compl hts hint, integral_singleton, hc, integral_smul_measure]
    rw [← integral_add_compl hts hfi, integral_singleton] at hfh
    have m1 : M.real {t} + M.real {t}ᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hts]; simp
    have q1 : Qm.real {t} + Qm.real {t}ᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hts]; simp
    have mc : M.real {t}ᶜ = (c : ℝ) * Qm.real {t}ᶜ := by
      have := congrArg (fun μ : Measure T => μ.real Set.univ) hc
      simp only [measureReal_def, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal] at this
      simpa [measureReal_def] using this
    simp only [smul_eq_mul, ENNReal.coe_toReal] at hfh ⊢
    have hJ : ∫ x in {t}ᶜ, f x ∂Qm = Qm.real {t}ᶜ * f t := by
      have : Qm.real {t} = 1 - Qm.real {t}ᶜ := by linarith
      rw [this] at hfh
      linarith
    rw [hJ]
    have : M.real {t} = 1 - (c : ℝ) * Qm.real {t}ᶜ := by linarith
    rw [this]
    ring
