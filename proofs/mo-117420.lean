import OMAStatements.S_mo_117420
import Mathlib

open Set OMA.S_mo_117420

namespace M4_117420

open Complex

noncomputable def g (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

noncomputable def f0 (z : ℂ) : ℝ := 1 / g z

noncomputable def ρ0 (t : ℝ) (z : ℂ) : ℂ := exp ((t : ℂ) * I) * z

noncomputable def μ0 (z : ℂ) : ℝ := -(1 / 2) * Real.log (g z)

lemma g_pos {z : ℂ} (hz : z ≠ 0) : 0 < g z := by
  unfold g
  by_contra h
  apply hz
  have h1 : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have h2 : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  exact Complex.ext h1 h2

lemma g_contDiff : ContDiff ℝ ⊤ g := by
  unfold g
  have h1 : ContDiff ℝ ⊤ (fun z : ℂ => z.re) := reCLM.contDiff
  have h2 : ContDiff ℝ ⊤ (fun z : ℂ => z.im) := imCLM.contDiff
  exact (h1.pow 2).add (h2.pow 2)

lemma isOpenU : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne

lemma f0_contDiff : ContDiffOn ℝ ⊤ f0 {z : ℂ | z ≠ 0} := by
  unfold f0
  exact contDiffOn_const.div g_contDiff.contDiffOn (fun z hz => (g_pos hz).ne')

lemma f0_pos : ∀ z ∈ {z : ℂ | z ≠ 0}, 0 < f0 z := fun z hz => by
  unfold f0; exact one_div_pos.mpr (g_pos hz)

lemma isAction : IsCircleAction {z : ℂ | z ≠ 0} ρ0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z _; simp [ρ0]
  · intro s t z _
    simp only [ρ0]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  · intro z _
    simp only [ρ0]
    have : ((2 * Real.pi : ℝ) : ℂ) * I = 2 * Real.pi * I := by push_cast; ring
    rw [this, Complex.exp_two_pi_mul_I, one_mul]
  · intro t z hz
    exact mul_ne_zero (Complex.exp_ne_zero _) hz
  · apply ContDiff.contDiffOn
    unfold ρ0
    have h1 : ContDiff ℝ ⊤ (fun q : ℝ × ℂ => ((q.1 : ℂ) * I)) :=
      (ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const
    have hexp : ContDiff ℝ ⊤ Complex.exp := Complex.contDiff_exp
    exact (hexp.comp h1).mul contDiff_snd

lemma hasDerivAt_ρ0 (z : ℂ) : HasDerivAt (fun t : ℝ => ρ0 t z) (I * z) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => ((t : ℂ) * I)) I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const I
  have h2 := (h1.cexp).mul_const z
  simpa [ρ0] using h2

lemma deriv_ρ0 (z : ℂ) : deriv (fun t : ℝ => ρ0 t z) 0 = I * z := (hasDerivAt_ρ0 z).deriv

lemma hasFDerivAt_g (z : ℂ) :
    HasFDerivAt g ((2 * z.re) • reCLM + (2 * z.im) • imCLM) z := by
  have h1 : HasFDerivAt (fun w : ℂ => w.re) reCLM z := reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℂ => w.im) imCLM z := imCLM.hasFDerivAt
  have := (h1.pow 2).add (h2.pow 2)
  have e : g = (fun x : ℂ => x.re ^ 2) + fun x => x.im ^ 2 := rfl
  rw [e]
  refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp

lemma fderiv_μ0 {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ μ0 z v = f0 z * ((I * z).re * v.im - (I * z).im * v.re) := by
  have hg := g_pos hz
  have h := ((hasFDerivAt_g z).log hg.ne').const_mul (-(1 / 2 : ℝ))
  have hμ : HasFDerivAt μ0 ((-(1 / 2 : ℝ)) • ((g z)⁻¹ • ((2 * z.re) • reCLM + (2 * z.im) • imCLM))) z := by
    unfold μ0; exact h
  rw [hμ.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.add_apply,
    reCLM_apply, imCLM_apply, smul_eq_mul, f0, mul_re, mul_im, I_re, I_im]
  unfold g at hg ⊢
  field_simp
  ring

lemma proper_μ0 (K : Set ℝ) (hK : IsCompact K) :
    IsCompact {z | z ∈ {z : ℂ | z ≠ 0} ∧ μ0 z ∈ K} := by
  obtain ⟨a, ha⟩ := hK.bddBelow
  obtain ⟨b, hb⟩ := hK.bddAbove
  set A : Set ℂ := {z | Real.exp (-2 * b) ≤ g z ∧ g z ≤ Real.exp (-2 * a)} with hA
  have hgc : Continuous g := g_contDiff.continuous
  have hAclosed : IsClosed A :=
    (isClosed_le continuous_const hgc).inter (isClosed_le hgc continuous_const)
  have hAbdd : Bornology.IsBounded A := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.exp (-a), fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖z‖ ^ 2 = g z := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; unfold g; ring
    have h2 : g z ≤ Real.exp (-a) ^ 2 := by
      rw [← Real.exp_nat_mul]; convert hz.2 using 2; push_cast; ring
    nlinarith [norm_nonneg z, Real.exp_pos (-a)]
  have hAcpt : IsCompact A := Metric.isCompact_of_isClosed_isBounded hAclosed hAbdd
  have hA0 : A ⊆ {z : ℂ | z ≠ 0} := by
    intro z hz hz0
    have : g z = 0 := by rw [hz0]; simp [g]
    have := hz.1
    linarith [Real.exp_pos (-2 * b)]
  have hμc : ContinuousOn μ0 A := by
    unfold μ0
    exact continuousOn_const.mul ((hgc.continuousOn).log fun z hz => (g_pos (hA0 hz)).ne')
  have hset : {z | z ∈ {z : ℂ | z ≠ 0} ∧ μ0 z ∈ K} = A ∩ μ0 ⁻¹' K := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨hz, hzK⟩
      have hgz := g_pos hz
      have h1 : a ≤ μ0 z := ha hzK
      have h2 : μ0 z ≤ b := hb hzK
      unfold μ0 at h1 h2
      refine ⟨⟨?_, ?_⟩, hzK⟩
      · rw [← Real.exp_log hgz]; exact Real.exp_le_exp.mpr (by linarith)
      · rw [← Real.exp_log hgz]; exact Real.exp_le_exp.mpr (by linarith)
    · rintro ⟨hzA, hzK⟩
      exact ⟨hA0 hzA, hzK⟩
  rw [hset]
  exact hAcpt.of_isClosed_subset (hμc.preimage_isClosed_of_isClosed hAclosed hK.isClosed)
    inter_subset_left

lemma isHam : IsHamiltonianProper {z : ℂ | z ≠ 0} f0 ρ0 μ0 := by
  refine ⟨?_, ?_, proper_μ0⟩
  · unfold μ0
    exact contDiffOn_const.mul (g_contDiff.contDiffOn.log fun z hz => (g_pos hz).ne')
  · intro z hz v
    rw [deriv_ρ0, fderiv_μ0 hz]

/-- The exponential covering. -/
lemma cov : IsCoveringMap fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) :=
  Complex.isCoveringMap_exp

lemma not_contractible : ¬ LoopContractible {z : ℂ | z ≠ 0} ρ0 1 := by
  rintro ⟨H, hHc, hHm, h0, h1, hends⟩
  -- the loop and the constant loop as continuous maps into ℂ \ {0}
  have hγ : ∀ s : unitInterval, exp ((2 * Real.pi * (s : ℝ) : ℝ) * I) ≠ 0 := fun _ => exp_ne_zero _
  let γ₀ : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun s => ⟨exp ((2 * Real.pi * (s : ℝ) : ℝ) * I), hγ s⟩, by fun_prop⟩
  let γ₁ : C(unitInterval, {z : ℂ // z ≠ 0}) := ContinuousMap.const _ ⟨1, one_ne_zero⟩
  have hmem : ∀ p : unitInterval × unitInterval, ((p.1 : ℝ), (p.2 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    fun p => ⟨p.1.2, p.2.2⟩
  have hcont : Continuous fun p : unitInterval × unitInterval => H ((p.1 : ℝ), (p.2 : ℝ)) :=
    hHc.comp_continuous (by fun_prop) hmem
  have hval : ∀ t s : unitInterval, H ((t : ℝ), (s : ℝ)) ≠ 0 := fun t s => hHm (hmem (t, s))
  let F : ContinuousMap.HomotopyRel γ₀ γ₁ {0, 1} :=
    { toFun := fun p => ⟨H ((p.1 : ℝ), (p.2 : ℝ)), hval p.1 p.2⟩
      continuous_toFun := hcont.subtype_mk _
      map_zero_left := fun s => by
        apply Subtype.ext
        simp only [γ₀, ContinuousMap.coe_mk]
        rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, h0 s s.2]
        simp [ρ0]
      map_one_left := fun s => by
        apply Subtype.ext
        simp only [γ₁, ContinuousMap.const_apply]
        rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, h1 s s.2]
      prop' := fun t s hs => by
        apply Subtype.ext
        simp only [γ₀, ContinuousMap.coe_mk]
        rcases hs with rfl | rfl
        · rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, (hends t t.2).1]
          simp
        · rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, (hends t t.2).2]
          have : ((2 * Real.pi * 1 : ℝ) : ℂ) * I = 2 * Real.pi * I := by push_cast; ring
          rw [this, Complex.exp_two_pi_mul_I] }
  have h₀ : γ₀ 0 = (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) 0 := by
    apply Subtype.ext; simp [γ₀]
  have h₁ : γ₁ 0 = (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) 0 := by
    apply Subtype.ext; simp [γ₁]
  have key := cov.liftPath_apply_one_eq_of_homotopicRel ⟨F⟩ 0 h₀ h₁
  -- identify the two lifts
  let Γ₀ : C(unitInterval, ℂ) := ⟨fun s => ((2 * Real.pi * (s : ℝ) : ℝ) : ℂ) * I, by fun_prop⟩
  have e₀ : Γ₀ = cov.liftPath γ₀ 0 h₀ := by
    rw [cov.eq_liftPath_iff']
    refine ⟨?_, ?_⟩
    · funext s; apply Subtype.ext; simp [Γ₀, γ₀]
    · simp [Γ₀]
  have e₁ : ContinuousMap.const unitInterval (0 : ℂ) = cov.liftPath γ₁ 0 h₁ := by
    rw [cov.eq_liftPath_iff']
    refine ⟨?_, ?_⟩
    · funext s; apply Subtype.ext; simp [γ₁]
    · simp
  rw [← e₀, ← e₁] at key
  simp [Γ₀, Real.pi_ne_zero, Complex.I_ne_zero] at key

end M4_117420

open M4_117420 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117420.main) := by
  intro h
  exact not_contractible (h _ isOpenU f0 f0_contDiff f0_pos ρ0 isAction μ0 isHam 1 one_ne_zero)
