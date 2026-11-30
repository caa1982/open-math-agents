import OMAStatements.S_mo_255393
import Mathlib

open OMA.S_mo_255393

theorem OMA.solution : type_of% @OMA.S_mo_255393.main := by
  intro Y L
  have h1 : ∀ t : ℝ, 0 < t → ‖integrand Y L t‖ = t ^ (-2 : ℝ) := by
    intro t ht
    unfold integrand
    have he : ∀ r : ℝ, ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
      intro r; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I r
    rw [norm_mul, he, mul_one, norm_div, norm_one, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ht.le, Real.rpow_neg ht.le, Real.rpow_two, one_div]
  refine ⟨h1, fun h => ?_⟩
  have h2 : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
    MeasureTheory.IntegrableOn.congr_fun (f := fun t => ‖integrand Y L t‖) h.norm
      (fun t ht => h1 t ht.1) measurableSet_Ioo
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at h2
  norm_num at h2
