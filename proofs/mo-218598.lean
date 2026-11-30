import OMAStatements.S_mo_218598
import Mathlib

open OMA.S_mo_218598
open scoped RealInnerProductSpace

/-- a linear isometry restricted to the unit sphere -/
noncomputable def s19bIso {m : ℕ} (L : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :
    Sphere m ≃ᵢ Sphere m where
  toFun x := ⟨L x, by rw [mem_sphere_zero_iff_norm, L.norm_map, ← mem_sphere_zero_iff_norm]; exact x.2⟩
  invFun x := ⟨L.symm x, by
    rw [mem_sphere_zero_iff_norm, L.symm.norm_map, ← mem_sphere_zero_iff_norm]; exact x.2⟩
  left_inv x := Subtype.ext (L.symm_apply_apply x)
  right_inv x := Subtype.ext (L.apply_symm_apply x)
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rw [Subtype.dist_eq, Subtype.dist_eq]; exact L.dist_map x y

lemma s19b_perm {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {N : ℕ} (q : Fin N → V) (c : ℝ) (hn : ∀ i, ‖q i‖ = 1) (hc : ∀ i j, i ≠ j → ⟪q i, q j⟫ = c)
    (σ : Equiv.Perm (Fin N)) : ∃ L : V ≃ₗᵢ[ℝ] V, ∀ i, L (q i) = q (σ i) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨LinearIsometryEquiv.refl ℝ V, fun i => rfl⟩
  | swap_mul f x y hxy ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨L.trans (Submodule.reflection (ℝ ∙ (q x - q y))ᗮ), fun i => ?_⟩
    rw [LinearIsometryEquiv.trans_apply, hL, Equiv.Perm.mul_apply]
    have hxy' : (Submodule.reflection (ℝ ∙ (q x - q y))ᗮ) (q x) = q y :=
      Submodule.reflection_sub (by rw [hn, hn])
    rcases eq_or_ne (f i) x with h | h
    · rw [h, Equiv.swap_apply_left, hxy']
    rcases eq_or_ne (f i) y with h' | h'
    · have e := Submodule.reflection_reflection (ℝ ∙ (q x - q y))ᗮ (q x)
      rw [hxy'] at e
      rw [h', Equiv.swap_apply_right, e]
    · rw [Equiv.swap_apply_of_ne_of_ne h h']
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left,
        hc _ _ (Ne.symm h), hc _ _ (Ne.symm h'), sub_self]

lemma s19b_sym {m N : ℕ} (q : Fin N → Sphere m) (c : ℝ) (hc1 : c ≠ 1)
    (hc : ∀ i j, i ≠ j → ⟪(q i : EuclideanSpace ℝ (Fin (m + 1))), q j⟫ = c) : IsSymmetricTuple q := by
  have hn : ∀ i, ‖(q i : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := fun i => norm_eq_of_mem_sphere (q i)
  refine ⟨fun i j hij => ?_, fun σ => ?_⟩
  · by_contra h
    have := hc i j h
    rw [hij, real_inner_self_eq_norm_sq, hn] at this
    exact hc1 (by rw [← this]; norm_num)
  · obtain ⟨L, hL⟩ := s19b_perm (fun i => (q i : EuclideanSpace ℝ (Fin (m + 1)))) c hn hc σ
    exact ⟨s19bIso L, fun i => Subtype.ext (hL i)⟩

lemma s19b_upper {m n : ℕ} (p : Fin n → Sphere m) (hp : IsSymmetricTuple p) : n ≤ m + 2 := by
  obtain ⟨hinj, hsym⟩ := hp
  rcases le_or_gt n 2 with h2 | h2
  · omega
  set q : Fin n → EuclideanSpace ℝ (Fin (m + 1)) := fun i => (p i : EuclideanSpace ℝ (Fin (m + 1))) with hqdef
  have hn : ∀ i, ‖q i‖ = 1 := fun i => norm_eq_of_mem_sphere (p i)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 < k + 1 := by omega
  set i0 : Fin (k + 1) := 0
  set i1 : Fin (k + 1) := ⟨1, hk⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set c := ⟪q i0, q i1⟫
  have hdist : ∀ i j, i ≠ j → dist (q i) (q j) = dist (q i0) (q i1) := by
    intro i j hij
    set t := Equiv.swap i0 i i1
    have hti : t ≠ i := by
      intro h
      have : Equiv.swap i0 i i1 = Equiv.swap i0 i i0 := by rw [Equiv.swap_apply_left]; exact h
      exact h01 ((Equiv.swap i0 i).injective this).symm
    set σ := Equiv.swap t j * Equiv.swap i0 i
    have hs0 : σ i0 = i := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hti) hij]
    have hs1 : σ i1 = j := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    obtain ⟨f, hf⟩ := hsym σ
    have := f.dist_eq (p i0) (p i1)
    rw [hf, hf, hs0, hs1, Subtype.dist_eq, Subtype.dist_eq] at this
    exact this
  have hinner : ∀ i j, i ≠ j → ⟪q i, q j⟫ = c := by
    intro i j hij
    have h1 := hdist i j hij
    rw [dist_eq_norm, dist_eq_norm] at h1
    have h2 : ‖q i - q j‖ ^ 2 = ‖q i0 - q i1‖ ^ 2 := by rw [h1]
    rw [norm_sub_sq_real, norm_sub_sq_real, hn, hn, hn, hn] at h2
    simp only [c]; linarith
  have hc1 : c < 1 := by
    have hne : q i0 ≠ q i1 := fun h => h01 (hinj (Subtype.ext h))
    have hpos : 0 < ‖q i0 - q i1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have h3 := norm_sub_sq_real (q i0) (q i1)
    rw [hn, hn] at h3
    have : 0 < ‖q i0 - q i1‖ ^ 2 := by positivity
    simp only [c]; linarith
  set u : Fin k → EuclideanSpace ℝ (Fin (m + 1)) := fun i => q i.succ - q 0 with hu
  have hgram : ∀ i j, ⟪u i, u j⟫ = (1 - c) * ((if i = j then 1 else 0) + 1) := by
    intro i j
    simp only [hu, inner_sub_left, inner_sub_right]
    rw [real_inner_self_eq_norm_sq (q 0), hn, hinner _ _ (Fin.succ_ne_zero i),
      hinner _ _ (Fin.succ_ne_zero j).symm]
    split_ifs with h
    · subst h
      rw [real_inner_self_eq_norm_sq, hn]; ring
    · rw [hinner _ _ (fun e => h (Fin.succ_injective _ e))]; ring
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : ⟪∑ i, g i • u i, ∑ j, g j • u j⟫ = 0 := by rw [hg, inner_zero_left]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hgram] at h0
    have h4 : ∑ i, ∑ j, g i * (g j * ((1 - c) * ((if j = i then 1 else 0) + 1))) =
        (1 - c) * (∑ i, g i ^ 2 + (∑ i, g i) ^ 2) := by
      have e : ∀ i j, g i * (g j * ((1 - c) * ((if j = i then 1 else 0) + 1))) =
          (1 - c) * (if j = i then g i * g j else 0) + (1 - c) * (g i * g j) := by
        intro i j; split_ifs <;> ring
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]
      rw [sq (∑ i, g i), Finset.sum_mul_sum, mul_add]
      simp only [sq, Finset.mul_sum]
    rw [h4] at h0
    have h5 : ∑ i, g i ^ 2 + (∑ i, g i) ^ 2 = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h (by linarith)
      · exact h
    have h6 : ∑ i, g i ^ 2 = 0 := by
      have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (g i))
      nlinarith [sq_nonneg (∑ i, g i)]
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (g i))).mp h6 i (Finset.mem_univ _)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at this
  omega

lemma s19b_inn {m : ℕ} (f g : Fin (m + 1) → ℝ) :
    ⟪(WithLp.toLp 2 f : EuclideanSpace ℝ (Fin (m + 1))), WithLp.toLp 2 g⟫ = ∑ j, f j * g j := by
  simp [PiLp.inner_apply, mul_comm]

lemma s19b_sum {m : ℕ} (a b : ℝ) (i i' : Fin (m + 1)) :
    ∑ j, (b + if j = i then a else 0) * (b + if j = i' then a else 0) =
      (m + 1) * b ^ 2 + 2 * a * b + (if i = i' then a ^ 2 else 0) := by
  have e : ∀ j : Fin (m + 1), (b + if j = i then a else 0) * (b + if j = i' then a else 0) =
      b * b + (if j = i' then a * b else 0) + (if j = i then a * b else 0) +
        (if j = i then (if i = i' then a * a else 0) else 0) := by
    intro j
    by_cases h1 : j = i <;> by_cases h2 : j = i' <;> by_cases h3 : i = i' <;> simp_all <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  split_ifs <;> push_cast <;> ring

lemma s19b_sum2 {m : ℕ} (a b d : ℝ) (i : Fin (m + 1)) :
    ∑ j, (b + if j = i then a else 0) * d = ((m + 1) * b + a) * d := by
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

lemma s19b_exists (m : ℕ) : ∃ p : Fin (m + 2) → Sphere m, IsSymmetricTuple p := by
  set s := Real.sqrt ((m : ℝ) + 1) with hsdef
  set t := Real.sqrt ((m : ℝ) + 2) with htdef
  have hs : s ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have ht : t ^ 2 = (m : ℝ) + 2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  set a := t / s
  set b := (1 - t) / s ^ 3
  set d := -1 / s
  set P : Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 1)) :=
    Fin.lastCases (WithLp.toLp 2 (fun _ => d)) (fun i => WithLp.toLp 2 (fun j => b + if j = i then a else 0))
  have hm : ((m : ℝ) + 1) = s ^ 2 := hs.symm
  have hA : ((m : ℝ) + 1) * b ^ 2 + 2 * a * b + a ^ 2 = 1 := by
    rw [hm]; simp only [a, b]; field_simp; linear_combination (s ^ 2) * ht - (s ^ 2) * hs - ht + hs
  have hB : ((m : ℝ) + 1) * b ^ 2 + 2 * a * b = -1 / (m + 1) := by
    rw [hm]; simp only [a, b]; field_simp; linear_combination (-1) * ht + hs
  have hC : (((m : ℝ) + 1) * b + a) * d = -1 / (m + 1) := by
    rw [hm]; simp only [a, b, d]; field_simp; ring
  have hD : ((m : ℝ) + 1) * (d * d) = 1 := by
    rw [hm]; simp only [d]; field_simp
  have hinn : ∀ i j : Fin (m + 2), ⟪P i, P j⟫ = if i = j then 1 else -1 / ((m : ℝ) + 1) := by
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        simp only [P, Fin.lastCases_last, s19b_inn, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, if_true]
        push_cast; linarith
      | cast j =>
        simp only [P, Fin.lastCases_last, Fin.lastCases_castSucc, s19b_inn]
        rw [if_neg (Fin.castSucc_ne_last j).symm, ← hC, ← s19b_sum2 a b d j]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [P, Fin.lastCases_last, Fin.lastCases_castSucc, s19b_inn]
        rw [if_neg (Fin.castSucc_ne_last i), ← hC, ← s19b_sum2 a b d i]
      | cast j =>
        simp only [P, Fin.lastCases_castSucc, s19b_inn, s19b_sum, Fin.castSucc_inj]
        split_ifs
        · linarith
        · linarith
  have hnorm : ∀ i, P i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
    intro i
    have := hinn i i
    rw [if_pos rfl, real_inner_self_eq_norm_sq] at this
    rw [mem_sphere_zero_iff_norm]
    have h0 := norm_nonneg (P i)
    nlinarith
  refine ⟨fun i => ⟨P i, hnorm i⟩, s19b_sym _ (-1 / (m + 1)) ?_ fun i j hij => ?_⟩
  · have : (0 : ℝ) < m + 1 := by positivity
    have : -1 / ((m : ℝ) + 1) < 0 := by apply div_neg_of_neg_of_pos <;> linarith
    linarith
  · simp only
    rw [hinn, if_neg hij]

theorem OMA.solution : type_of% @OMA.S_mo_218598.main := by
  intro m
  exact ⟨s19b_exists m, fun n ⟨p, hp⟩ => s19b_upper p hp⟩
