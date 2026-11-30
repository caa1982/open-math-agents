import OMAStatements.S_mo_296087
import Mathlib

open OMA.S_mo_296087

theorem OMA.solution : type_of% @OMA.S_mo_296087.main := by
  intro n hn Ω _ μ _ w p hint hsum heq
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set i0 : Fin n := ⟨0, hn⟩
  set c : ℝ := ∫ ω, w i0 ω ∂μ with hc
  have hall : ∀ i, (∫ ω, w i ω ∂μ) = c := fun i => heq i i0
  have htot : (∑ i, ∫ ω, w i ω ∂μ) = 1 := by
    rw [← MeasureTheory.integral_finsetSum _ (fun i _ => hint i)]
    rw [MeasureTheory.integral_congr_ae (g := fun _ => (1 : ℝ))
      (by filter_upwards [hsum] with ω hω; simpa using hω)]
    simp
  simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
  rw [MeasureTheory.integral_finsetSum _ (fun i _ => (hint i).const_mul (p i))]
  simp only [MeasureTheory.integral_const_mul, hall]
  rw [← Finset.sum_mul]
  have hc' : c = 1 / (n : ℝ) := by
    rw [eq_div_iff hn']
    linarith
  rw [hc', mul_one_div]
