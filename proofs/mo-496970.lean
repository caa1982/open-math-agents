import OMAStatements.S_mo_496970
import Mathlib

open OMA.S_mo_496970
open MeasureTheory

lemma termB (μ ν : ProbabilityMeasure ℝ) (t : ℝ) :
    ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) ≤ 2 := by
  have h1 := norm_charFun_le_one (μ := (μ : Measure ℝ)) t
  have h2 := norm_charFun_le_one (μ := (ν : Measure ℝ)) t
  have h3 := norm_sub_le (charFun (μ : Measure ℝ) t) (charFun (ν : Measure ℝ) t)
  have he : 1 ≤ Real.exp (2 * |t|) := Real.one_le_exp (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t)]

lemma bdd (μ ν : ProbabilityMeasure ℝ) : BddAbove (Set.range fun t : ℝ =>
    ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|)) :=
  ⟨2, by rintro _ ⟨t, rfl⟩; exact termB μ ν t⟩

lemma le_fd (μ ν : ProbabilityMeasure ℝ) (t : ℝ) :
    ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) ≤
      fourierDist μ ν :=
  le_ciSup (bdd μ ν) t

theorem OMA.solution : type_of% @OMA.S_mo_496970.main := by
  refine ⟨fun μ ν => le_trans (by positivity) (le_fd μ ν 0), ?_, ?_, ?_, ?_⟩
  · intro μ ν
    constructor
    · intro h
      have hc : charFun (μ : Measure ℝ) = charFun (ν : Measure ℝ) := by
        funext t
        have := le_fd μ ν t
        rw [h] at this
        have h0 : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ = 0 := by
          have hp := Real.exp_pos (2 * |t|)
          have hn := norm_nonneg (charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t)
          have : ‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ / Real.exp (2 * |t|) = 0 :=
            le_antisymm this (by positivity)
          rcases div_eq_zero_iff.mp this with h' | h'
          · exact h'
          · linarith
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      haveI : IsProbabilityMeasure (μ : Measure ℝ) := μ.2
      haveI : IsProbabilityMeasure (ν : Measure ℝ) := ν.2
      exact ProbabilityMeasure.toMeasure_injective (Measure.ext_of_charFun hc)
    · rintro rfl
      unfold fourierDist
      simp
  · intro μ ν
    unfold fourierDist
    congr 1
    funext t
    rw [norm_sub_rev]
  · intro μ ν ξ
    refine ciSup_le fun t => ?_
    have h := norm_add_le (charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t)
      (charFun (ν : Measure ℝ) t - charFun (ξ : Measure ℝ) t)
    rw [sub_add_sub_cancel] at h
    calc ‖charFun (μ : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖ / Real.exp (2 * |t|)
        ≤ (‖charFun (μ : Measure ℝ) t - charFun (ν : Measure ℝ) t‖ +
            ‖charFun (ν : Measure ℝ) t - charFun (ξ : Measure ℝ) t‖) / Real.exp (2 * |t|) :=
          div_le_div_of_nonneg_right h (by positivity)
      _ ≤ fourierDist μ ν + fourierDist ν ξ := by
          rw [add_div]; exact add_le_add (le_fd μ ν t) (le_fd ν ξ t)
  · intro n C μ ν hn hC _ _ hT
    refine ciSup_le fun t => ?_
    have hf : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (t * z * Complex.I)) (Metric.ball 0 2) :=
      Differentiable.differentiableOn (by fun_prop)
    have hK : ∀ z ∈ Metric.ball (0 : ℂ) 2, ‖Complex.exp (t * z * Complex.I)‖ ≤ Real.exp (2 * |t|) := by
      intro z hz
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hz' : ‖z‖ < 2 := by simpa using hz
      have hre : (↑t * z * Complex.I).re = -(t * z.im) := by simp
      rw [hre]
      have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      have h2 : -(t * z.im) ≤ |t| * |z.im| := by
        rw [← abs_mul]; exact neg_le_abs _
      nlinarith [abs_nonneg t]
    have := hT _ _ hf hK
    rw [← charFun_apply_real, ← charFun_apply_real] at this
    rw [div_le_iff₀ (by positivity)]
    exact this
