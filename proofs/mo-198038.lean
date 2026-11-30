import OMAStatements.S_mo_198038
import Mathlib

open OMA.S_mo_198038

open MeasureTheory

/- Proof. (1) Split the piecewise integral over A and its complement and use that V has mean
zero: the integral of d V over the complement is minus its integral over A. (2) is (1) with the
two set integrals equal. (3) Bathtub principle: with B = {Z >= z}, the parts of A and B outside
their intersection have equal measure, Z < z on A minus B and Z >= z on B minus A. -/

theorem OMA.solution : type_of% @OMA.S_mo_198038.main := by
  intro Ω _ μ _ A hA c d U V hU hV hV0
  classical
  have h1 : payoff μ A c d U V = ∫ ω in A, c * U ω - d * V ω ∂μ := by
    unfold payoff
    have hdV : ∫ x, d * V x ∂μ = 0 := by rw [integral_const_mul, hV0, mul_zero]
    rw [integral_piecewise hA ((hU.const_mul c).integrableOn) ((hV.const_mul d).integrableOn),
      setIntegral_compl hA (hV.const_mul d), hdV,
      integral_sub ((hU.const_mul c).integrableOn) ((hV.const_mul d).integrableOn)]
    ring
  refine ⟨h1, ?_, ?_⟩
  · intro hUV
    rw [h1, integral_sub ((hU.const_mul c).integrableOn) ((hV.const_mul d).integrableOn),
      integral_const_mul, integral_const_mul, hUV]
    ring
  · intro Z z hZ hZi hμ
    set B := {ω | z ≤ Z ω} with hBdef
    have hB : MeasurableSet B := measurableSet_le measurable_const hZ
    have eA := integral_inter_add_sdiff₀ (μ := μ) hB.nullMeasurableSet (hZi.integrableOn (s := A))
    have eB := integral_inter_add_sdiff₀ (μ := μ) hA.nullMeasurableSet (hZi.integrableOn (s := B))
    have hAB : ∫ ω in A \ B, Z ω ∂μ ≤ z * μ.real (A \ B) := by
      have := setIntegral_mono_on (μ := μ) (s := A \ B) hZi.integrableOn
        (integrableOn_const (C := z) (measure_ne_top _ _)) (hA.diff hB)
        (fun ω hω => le_of_lt (not_le.mp hω.2))
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
    have hBA : z * μ.real (B \ A) ≤ ∫ ω in B \ A, Z ω ∂μ := by
      have := setIntegral_mono_on (μ := μ) (s := B \ A)
        (integrableOn_const (C := z) (measure_ne_top _ _)) hZi.integrableOn (hB.diff hA)
        (fun ω hω => hω.1)
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
    have mA := measureReal_inter_add_sdiff₀ (μ := μ) (s := A) hB.nullMeasurableSet
    have mB := measureReal_inter_add_sdiff₀ (μ := μ) (s := B) hA.nullMeasurableSet
    rw [Set.inter_comm] at mB
    have heq : μ.real (A \ B) = μ.real (B \ A) := by linarith
    rw [← eA, ← eB, Set.inter_comm B A]
    rw [heq] at hAB
    linarith
