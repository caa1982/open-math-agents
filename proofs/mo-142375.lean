import OMAStatements.S_mo_142375
import Mathlib

open OMA.S_mo_142375

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_142375.main := by
  intro H _ _ _ A hsym hc0
  obtain ⟨c, hc, hcoer⟩ := hc0
  set V := A.kerᗮ with hV
  have hAV : ∀ u, A u ∈ V := by
    intro u
    rw [Submodule.mem_orthogonal]
    intro k hk
    have hk' : A k = 0 := hk
    rw [← hsym k u, hk', inner_zero_left]
  let a : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ (E := H)).bilinearComp (A ∘L V.subtypeL) V.subtypeL
  have ha : ∀ v w : V, a v w = ⟪A v, w⟫ := fun v w => rfl
  have hcoerV : IsCoercive a := by
    refine ⟨c, hc, fun u => ?_⟩
    rw [ha]
    have := hcoer u u.2
    have hn : ‖u‖ = ‖(u : H)‖ := rfl
    rw [hn]
    nlinarith
  let Φ := hcoerV.continuousLinearEquivOfBilin
  have hΦ : ∀ v : V, ((Φ v : V) : H) = A v := by
    intro v
    have hmem : (Φ v : H) - A v ∈ V := V.sub_mem (Φ v).2 (hAV v)
    have horth : ∀ w ∈ V, ⟪w, (Φ v : H) - A v⟫ = 0 := by
      intro w hw
      have e := IsCoercive.continuousLinearEquivOfBilin_apply hcoerV v ⟨w, hw⟩
      rw [ha] at e
      rw [Submodule.coe_inner] at e
      rw [inner_sub_right, real_inner_comm, e, real_inner_comm]
      simp
    have := horth _ hmem
    exact sub_eq_zero.mp (inner_self_eq_zero.mp this)
  let B : H →L[ℝ] H := V.subtypeL ∘L (Φ.symm : V →L[ℝ] V) ∘L V.orthogonalProjectionOnto
  have hB : ∀ f, B f = ((Φ.symm (V.orthogonalProjectionOnto f) : V) : H) := fun f => rfl
  have hBV : ∀ f, B f ∈ V := fun f => (Φ.symm (V.orthogonalProjectionOnto f)).2
  have hAB : ∀ f, A (B f) = V.starProjection f := by
    intro f
    rw [hB, ← hΦ, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hperp : ∀ f, ∀ u ∈ V, ⟪u, f - V.starProjection f⟫ = 0 := fun f =>
    (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal f)
  have hpin : IsPinv A B := by
    intro f
    refine ⟨hBV f, fun v => ?_⟩
    rw [hAB]
    exact hperp f (A v) (hAV v)
  have hself : ∀ f, ⟪B f, f⟫ = ⟪A (B f), B f⟫ := by
    intro f
    have := hperp f (B f) (hBV f)
    rw [inner_sub_right, ← hAB] at this
    rw [real_inner_comm (A (B f)) (B f)] at this
    linarith
  refine ⟨B, hpin, ?_, ?_, ?_⟩
  · intro B' hB'
    funext f
    obtain ⟨h1, h2⟩ := hB' f
    obtain ⟨h3, h4⟩ := hpin f
    have hdV : B' f - B f ∈ V := V.sub_mem h1 h3
    have hAd : ∀ v, ⟪A v, A (B' f - B f)⟫ = 0 := by
      intro v
      have e1 := h2 v
      have e2 := h4 v
      rw [inner_sub_right] at e1 e2
      rw [map_sub, inner_sub_right]
      linarith
    have hz : A (B' f - B f) = 0 := inner_self_eq_zero.mp (hAd _)
    have hdK : B' f - B f ∈ A.ker := hz
    have : B' f - B f = 0 :=
      inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hdV _ hdK)
    exact sub_eq_zero.mp this
  · intro f
    rw [hself]
    have := hcoer (B f) (hBV f)
    have : 0 ≤ c * ‖B f‖ ^ 2 := by positivity
    linarith
  · refine ⟨c / (‖A‖ + 1) ^ 2, by positivity, ?_⟩
    rintro f ⟨g, rfl⟩
    have hP : A (B (A g)) = A g := by
      rw [hAB]
      exact Submodule.starProjection_eq_self_iff.mpr (hAV g)
    rw [hself]
    have h1 := hcoer (B (A g)) (hBV _)
    have h2 : ‖A g‖ ≤ (‖A‖ + 1) * ‖B (A g)‖ := by
      calc ‖A g‖ = ‖A (B (A g))‖ := by rw [hP]
        _ ≤ ‖A‖ * ‖B (A g)‖ := A.le_opNorm _
        _ ≤ (‖A‖ + 1) * ‖B (A g)‖ := by nlinarith [norm_nonneg (B (A g))]
    have hpos : 0 < ‖A‖ + 1 := by positivity
    calc c / (‖A‖ + 1) ^ 2 * ‖A g‖ ^ 2
        ≤ c / (‖A‖ + 1) ^ 2 * ((‖A‖ + 1) * ‖B (A g)‖) ^ 2 := by
          gcongr
      _ = c * ‖B (A g)‖ ^ 2 := by field_simp
      _ ≤ _ := h1
