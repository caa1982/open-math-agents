import OMAStatements.S_mo_298252
import Mathlib

open OMA.S_mo_298252

namespace HV26mo298252

lemma walk_abs (f : Site → ℝ) : ∀ k x, |walk f k x| ≤ walk (fun y => |f y|) k x := by
  intro k
  induction k with
  | zero => intro x; simp [walk]
  | succ k ih =>
    rintro ⟨a, b⟩
    simp only [walk]
    have h1 := abs_le.mp (ih (a + 1, b))
    have h2 := abs_le.mp (ih (a - 1, b))
    have h3 := abs_le.mp (ih (a, b + 1))
    have h4 := abs_le.mp (ih (a, b - 1))
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

lemma walk_bound (f : Site → ℝ) (C : ℝ) (hC : ∀ y, |f y| ≤ C) :
    ∀ k x, walk (fun y => |f y|) k x ≤ C := by
  intro k
  induction k with
  | zero => intro x; simpa [walk] using hC x
  | succ k ih =>
    rintro ⟨a, b⟩
    simp only [walk]
    linarith [ih (a + 1, b), ih (a - 1, b), ih (a, b + 1), ih (a, b - 1)]

lemma walk_nonneg (f : Site → ℝ) (k : ℕ) (x : Site) : 0 ≤ walk (fun y => |f y|) k x := by
  have := walk_abs (fun y => |f y|) k x
  simp only [abs_abs] at this
  exact le_trans (abs_nonneg _) this

end HV26mo298252

open HV26mo298252 in
theorem OMA.solution : type_of% @OMA.S_mo_298252.main := by
  have P1 : ∀ (f : Site → ℝ) (x : Site) (R : NNReal) (z : ℂ),
      ‖z‖ < (R : ℝ) →
      Summable (fun k : ℕ => walk (fun y => |f y|) k x / k.factorial * (R : ℝ) ^ k) →
      AnalyticAt ℂ (mean f x) z := by
    intro f x R z hz hs
    let c : ℕ → ℂ := fun k => ((walk f k x / k.factorial : ℝ) : ℂ)
    have hrad : (R : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
      apply FormalMultilinearSeries.le_radius_of_summable_norm
      refine hs.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      rw [FormalMultilinearSeries.ofScalars_norm]
      gcongr
      simp only [c, Complex.norm_real, Real.norm_eq_abs, abs_div, Nat.abs_cast]
      gcongr
      exact walk_abs f n x
    have han : AnalyticAt ℂ (FormalMultilinearSeries.ofScalarsSum c) z := by
      apply (FormalMultilinearSeries.ofScalars ℂ c).analyticOnNhd
      rw [Metric.mem_eball, edist_zero_right]
      refine lt_of_lt_of_le ?_ hrad
      exact_mod_cast hz
    have heq : mean f x = fun w => Complex.exp (-w) * FormalMultilinearSeries.ofScalarsSum c w := by
      funext w
      simp only [mean, FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul, c]
    rw [heq]
    exact AnalyticAt.mul (by fun_prop) han
  refine ⟨P1, ?_⟩
  rintro f ⟨C, hC⟩ x z
  have hRr : ((‖z‖₊ + 1 : NNReal) : ℝ) = ‖z‖ + 1 := by simp
  apply P1 f x (‖z‖₊ + 1) z (by rw [hRr]; linarith)
  rw [hRr]
  have hs := (Real.summable_pow_div_factorial (‖z‖ + 1)).mul_left C
  refine hs.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
  · exact mul_nonneg (div_nonneg (walk_nonneg f n x) (by positivity)) (by positivity)
  · have hb := walk_bound f C hC n x
    have hp : 0 ≤ (‖z‖ + 1) ^ n / (n.factorial : ℝ) := by positivity
    calc walk (fun y => |f y|) n x / (n.factorial : ℝ) * (‖z‖ + 1) ^ n
        = walk (fun y => |f y|) n x * ((‖z‖ + 1) ^ n / (n.factorial : ℝ)) := by ring
      _ ≤ C * ((‖z‖ + 1) ^ n / (n.factorial : ℝ)) := by gcongr
