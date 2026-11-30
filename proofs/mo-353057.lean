import OMAStatements.S_mo_353057
import Mathlib

open OMA.S_mo_353057
open MvPolynomial

/-- coefficients at monomials with x-degree one vanish -/
def S19G {k : Type} [Field k] (p : MvPolynomial (Fin 2) k) : Prop :=
  ∀ m : Fin 2 →₀ ℕ, m 0 = 1 → coeff m p = 0

/-- the coefficient of x itself vanishes -/
def S19H {k : Type} [Field k] (p : MvPolynomial (Fin 2) k) : Prop :=
  ∀ m : Fin 2 →₀ ℕ, m 0 = 1 → m 1 = 0 → coeff m p = 0

lemma s19_r2 {k : Type} [Field k] : (X 0 ^ 2 : MvPolynomial (Fin 2) k) ∈ OMA.S_mo_353057.R k := by
  unfold OMA.S_mo_353057.R; exact Algebra.subset_adjoin (by simp)
lemma s19_r3 {k : Type} [Field k] : (X 0 ^ 3 : MvPolynomial (Fin 2) k) ∈ OMA.S_mo_353057.R k := by
  unfold OMA.S_mo_353057.R; exact Algebra.subset_adjoin (by simp)
lemma s19_r1 {k : Type} [Field k] : (X 1 : MvPolynomial (Fin 2) k) ∈ OMA.S_mo_353057.R k := by
  unfold OMA.S_mo_353057.R; exact Algebra.subset_adjoin (by simp)
lemma s19_s2 {k : Type} [Field k] : (X 0 ^ 2 : MvPolynomial (Fin 2) k) ∈ OMA.S_mo_353057.S k := by
  unfold OMA.S_mo_353057.S; exact Algebra.subset_adjoin (by simp)
lemma s19_s1 {k : Type} [Field k] : (X 1 : MvPolynomial (Fin 2) k) ∈ OMA.S_mo_353057.S k := by
  unfold OMA.S_mo_353057.S; exact Algebra.subset_adjoin (by simp)
lemma s19_sxy {k : Type} [Field k] : (X 0 * X 1 : MvPolynomial (Fin 2) k) ∈ OMA.S_mo_353057.S k := by
  unfold OMA.S_mo_353057.S; exact Algebra.subset_adjoin (by simp)

lemma s19_G_mul {k : Type} [Field k] {p q : MvPolynomial (Fin 2) k}
    (hp : S19G p) (hq : S19G q) : S19G (p * q) := by
  intro m hm
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  replace hx : x.1 + x.2 = m := by simpa using hx
  have h0 : x.1 0 + x.2 0 = 1 := by rw [← Finsupp.add_apply, hx, hm]
  rcases Nat.eq_zero_or_pos (x.1 0) with h | h
  · rw [hq x.2 (by omega), mul_zero]
  · rw [hp x.1 (by omega), zero_mul]

lemma s19_H_mul {k : Type} [Field k] {p q : MvPolynomial (Fin 2) k}
    (hp : S19H p) (hq : S19H q) : S19H (p * q) := by
  intro m hm hm1
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  replace hx : x.1 + x.2 = m := by simpa using hx
  have h0 : x.1 0 + x.2 0 = 1 := by rw [← Finsupp.add_apply, hx, hm]
  have h1 : x.1 1 + x.2 1 = 0 := by rw [← Finsupp.add_apply, hx, hm1]
  rcases Nat.eq_zero_or_pos (x.1 0) with h | h
  · rw [hq x.2 (by omega) (by omega), mul_zero]
  · rw [hp x.1 (by omega) (by omega), zero_mul]

lemma s19_mono_G {k : Type} [Field k] (s : Fin 2 →₀ ℕ) (hs : s 0 ≠ 1) (c : k) :
    S19G (monomial s c) := by
  intro m hm
  classical
  rw [coeff_monomial, if_neg]
  rintro rfl
  exact hs hm

lemma s19_mono_H {k : Type} [Field k] (s : Fin 2 →₀ ℕ) (hs : s 0 ≠ 1 ∨ s 1 ≠ 0) (c : k) :
    S19H (monomial s c) := by
  intro m hm hm1
  classical
  rw [coeff_monomial, if_neg]
  rintro rfl
  omega

lemma s19_R_G {k : Type} [Field k] {p : MvPolynomial (Fin 2) k} (hp : p ∈ OMA.S_mo_353057.R k) : S19G p := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · rw [X_pow_eq_monomial]; exact s19_mono_G _ (by simp) _
    · rw [X_pow_eq_monomial]; exact s19_mono_G _ (by simp) _
    · rw [X, ]; exact s19_mono_G _ (by simp) _
  | algebraMap r =>
    rw [MvPolynomial.algebraMap_eq, ← monomial_zero']; exact s19_mono_G _ (by simp) _
  | add x y _ _ hx hy => intro m hm; rw [coeff_add, hx m hm, hy m hm, add_zero]
  | mul x y _ _ hx hy => exact s19_G_mul hx hy

lemma s19_S_H {k : Type} [Field k] {p : MvPolynomial (Fin 2) k} (hp : p ∈ S k) : S19H p := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [X_pow_eq_monomial]; exact s19_mono_H _ (by simp) _
    · rw [X_pow_eq_monomial]; exact s19_mono_H _ (by simp) _
    · rw [X]; exact s19_mono_H _ (by simp) _
    · rw [X, X, monomial_mul, one_mul]; exact s19_mono_H _ (by simp) _
  | algebraMap r =>
    rw [MvPolynomial.algebraMap_eq, ← monomial_zero']; exact s19_mono_H _ (by simp) _
  | add x y _ _ hx hy => intro m hm hm1; rw [coeff_add, hx m hm hm1, hy m hm hm1, add_zero]
  | mul x y _ _ hx hy => exact s19_H_mul hx hy

lemma s19_xpow {k : Type} [Field k] (a : ℕ) (ha : a ≠ 1) : (X 0 : MvPolynomial (Fin 2) k) ^ a ∈ OMA.S_mo_353057.R k := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    rcases (by omega : a = 0 ∨ a = 2 ∨ a = 3 ∨ 4 ≤ a) with rfl | rfl | rfl | h
    · rw [pow_zero]; exact one_mem _
    · exact s19_r2
    · exact s19_r3
    · have e : a = 2 + (a - 2) := by omega
      rw [e, pow_add]
      exact mul_mem s19_r2 (ih _ (by omega) (by omega))

lemma s19_mono_eq {k : Type} [Field k] (v : Fin 2 →₀ ℕ) (c : k) :
    monomial v c = C c * (X 0 ^ v 0 * X 1 ^ v 1) := by
  have hv : Finsupp.single 0 (v 0) + Finsupp.single 1 (v 1) = v := by
    ext i; fin_cases i <;> simp
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, C_mul_monomial, hv]
  simp

lemma s19_G_R {k : Type} [Field k] {p : MvPolynomial (Fin 2) k} (hp : S19G p) : p ∈ OMA.S_mo_353057.R k := by
  rw [p.as_sum]
  refine Subalgebra.sum_mem _ fun v hv => ?_
  have hv0 : v 0 ≠ 1 := fun h => (mem_support_iff.mp hv) (hp v h)
  rw [s19_mono_eq, ← MvPolynomial.algebraMap_eq]
  refine mul_mem (Subalgebra.algebraMap_mem _ _) (mul_mem (s19_xpow _ hv0) ?_)
  exact pow_mem s19_r1 _

lemma s19_units {k : Type} [Field k] (T : Subalgebra k (MvPolynomial (Fin 2) k))
    (u : MvPolynomial (Fin 2) k) :
    (∃ h : u ∈ T, IsUnit (⟨u, h⟩ : T)) ↔ ∃ r : k, r ≠ 0 ∧ u = C r := by
  constructor
  · rintro ⟨h, hu⟩
    have : IsUnit u := hu.map T.val
    obtain ⟨r, hr, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).mp this
    exact ⟨r, hr.ne_zero, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    have h1 : (C r : MvPolynomial (Fin 2) k) ∈ T := by
      rw [← MvPolynomial.algebraMap_eq]; exact Subalgebra.algebraMap_mem _ _
    have h2 : (C r⁻¹ : MvPolynomial (Fin 2) k) ∈ T := by
      rw [← MvPolynomial.algebraMap_eq]; exact Subalgebra.algebraMap_mem _ _
    refine ⟨h1, IsUnit.of_mul_eq_one ⟨_, h2⟩ ?_⟩
    apply Subtype.ext
    change C r * C r⁻¹ = 1
    rw [← C_mul, mul_inv_cancel₀ hr, C_1]

lemma s19_X1_not_C {k : Type} [Field k] (r : k) : (X 1 : MvPolynomial (Fin 2) k) ≠ C r := by
  intro h
  have := congrArg (coeff (Finsupp.single 1 1)) h
  classical
  rw [coeff_C, if_neg (fun h' => by simpa using (congrArg (fun f => f 1) h'))] at this
  rw [coeff_X, if_pos rfl] at this
  exact one_ne_zero this

theorem OMA.solution : type_of% @OMA.S_mo_353057.main := by
  intro k _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Algebra.adjoin_mono (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
  · intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact isIntegral_algebraMap (x := (⟨X 0 ^ 2, s19_r2⟩ : OMA.S_mo_353057.R k))
      · exact isIntegral_algebraMap (x := (⟨X 0 ^ 3, s19_r3⟩ : OMA.S_mo_353057.R k))
      · exact isIntegral_algebraMap (x := (⟨X 1, s19_r1⟩ : OMA.S_mo_353057.R k))
      · refine IsIntegral.of_pow (n := 2) two_pos ?_
        have hm : (X 0 * X 1 : MvPolynomial (Fin 2) k) ^ 2 ∈ OMA.S_mo_353057.R k := by
          rw [mul_pow]
          exact mul_mem s19_r2 (pow_mem s19_r1 _)
        exact isIntegral_algebraMap (x := (⟨_, hm⟩ : OMA.S_mo_353057.R k))
    | algebraMap r =>
      have hm : algebraMap k (MvPolynomial (Fin 2) k) r ∈ OMA.S_mo_353057.R k := Subalgebra.algebraMap_mem _ _
      exact isIntegral_algebraMap (x := (⟨_, hm⟩ : OMA.S_mo_353057.R k))
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => exact hx.mul hy
  · intro s _
    refine ⟨s * X 0 ^ 2, s19_G_R ?_, X 0 ^ 2, s19_r2,
      pow_ne_zero _ (X_ne_zero _), rfl⟩
    intro m hm
    rw [X_pow_eq_monomial, coeff_mul_monomial', if_neg]
    intro h
    have := h 0
    simp at this
    omega
  · intro u
    rw [s19_units, s19_units]
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      exact X_ne_zero (1 : Fin 2) (congrArg Subtype.val h)
    · intro h
      obtain ⟨r, _, hr⟩ := (s19_units (OMA.S_mo_353057.R k) (X 1)).mp ⟨_, h⟩
      exact s19_X1_not_C r hr
    · rintro a b ⟨c, hc⟩
      have hA : (X 1 : MvPolynomial (Fin 2) k) ∣ a.val * b.val := ⟨c.val, congrArg Subtype.val hc⟩
      have key : ∀ t : R k, (X 1 : MvPolynomial (Fin 2) k) ∣ t.val → yR k ∣ t := by
        rintro t ⟨q, hq⟩
        have hqG : S19G q := by
          intro m hm
          rw [← coeff_mul_X m 1 q, mul_comm, ← hq]
          exact s19_R_G t.2 _ (by simpa using hm)
        exact ⟨⟨q, s19_G_R hqG⟩, Subtype.ext hq⟩
      rcases X_prime.dvd_or_dvd hA with h | h
      · exact Or.inl (key a h)
      · exact Or.inr (key b h)
  · intro hP
    have hxy : (X 0 * X 1 : MvPolynomial (Fin 2) k) ∈ S k := s19_sxy
    have hx2y : (X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) k) ∈ S k :=
      mul_mem s19_s2 s19_s1
    have hd : yS k ∣ (⟨_, hxy⟩ : S k) * ⟨_, hxy⟩ := ⟨⟨_, hx2y⟩, Subtype.ext (by
      change (X 0 * X 1) * (X 0 * X 1) = X 1 * (X 0 ^ 2 * X 1); ring)⟩
    rcases hP.dvd_or_dvd hd with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
    · have e : (X 0 * X 1 : MvPolynomial (Fin 2) k) = X 1 * q.val := congrArg Subtype.val hq
      have e2 : q.val = X 0 := by
        rw [mul_comm] at e
        exact (mul_left_cancel₀ (X_ne_zero (1 : Fin 2)) e).symm
      have hq2 : (X 0 : MvPolynomial (Fin 2) k) ∈ S k := e2 ▸ q.2
      have := s19_S_H hq2 (Finsupp.single 0 1) (by simp) (by simp)
      classical
      simp at this
