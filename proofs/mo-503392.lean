import OMAStatements.S_mo_503392
import Mathlib

open OMA.S_mo_503392
open scoped TensorProduct

namespace HV503392

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

omit [CharZero K] in
theorem rs_zero (F : V →ₗ[K] V) (v : V) (m : ℕ) : rootString F v m 0 = v := rfl

omit [CharZero K] in
theorem rs_succ (F : V →ₗ[K] V) (v : V) (m j : ℕ) :
    rootString F v m (j + 1) =
      (((j : K) + 1) * ((m : K) - (j : K)))⁻¹ • F (rootString F v m j) := rfl

theorem coef_ne (m j : ℕ) (hj : j < m) : ((j : K) + 1) * ((m : K) - (j : K)) ≠ 0 := by
  have h1 : ((j : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have h2 : ((m : K) - (j : K)) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (Nat.ne_of_gt hj)
  exact mul_ne_zero h1 h2

theorem F_rs (F : V →ₗ[K] V) (v : V) (m j : ℕ) (hj : j < m) :
    F (rootString F v m j) =
      (((j : K) + 1) * ((m : K) - (j : K))) • rootString F v m (j + 1) := by
  rw [rs_succ, smul_smul, mul_inv_cancel₀ (coef_ne m j hj), one_smul]

theorem H_rs (F H : V →ₗ[K] V) (v : V) (m : ℕ) (hv : H v = (m : K) • v)
    (hHF : H.comp F - F.comp H = (-2 : K) • F) (j : ℕ) :
    H (rootString F v m j) = ((m : K) - 2 * (j : K)) • rootString F v m j := by
  induction j with
  | zero => simp [rs_zero, hv]
  | succ j ih =>
    have key : H (F (rootString F v m j)) =
        F (H (rootString F v m j)) + (-2 : K) • F (rootString F v m j) := by
      have := LinearMap.congr_fun hHF (rootString F v m j)
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at this
      rw [← this]; abel
    rw [rs_succ, map_smul, key, ih, map_smul, ← add_smul, smul_smul, smul_smul]
    congr 1
    push_cast; ring

theorem E_rs (E F H : V →ₗ[K] V) (v : V) (m : ℕ) (hE : E v = 0) (hv : H v = (m : K) • v)
    (hEF : E.comp F - F.comp E = H) (hHF : H.comp F - F.comp H = (-2 : K) • F) :
    ∀ j, j < m → E (rootString F v m (j + 1)) = rootString F v m j := by
  have key : ∀ x, E (F x) = F (E x) + H x := by
    intro x
    have := LinearMap.congr_fun hEF x
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at this
    rw [← this]; abel
  intro j
  induction j with
  | zero =>
    intro hm
    rw [rs_succ, map_smul, key, rs_zero, hE, map_zero, zero_add, hv, smul_smul]
    have : ((m : K)) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hm)
    rw [show (((0 : ℕ) : K) + 1) * ((m : K) - ((0 : ℕ) : K)) = (m : K) by push_cast; ring,
      inv_mul_cancel₀ this, one_smul]
  | succ j ih =>
    intro hm
    rw [rs_succ, map_smul, key, ih (by omega), F_rs F v m j (by omega), H_rs F H v m hv hHF,
      ← add_smul, smul_smul]
    have hc := coef_ne (K := K) m (j + 1) hm
    rw [show (((j : K) + 1) * ((m : K) - (j : K)) + ((m : K) - 2 * ((j + 1 : ℕ) : K))) =
      ((((j + 1 : ℕ) : K) + 1) * ((m : K) - ((j + 1 : ℕ) : K))) by push_cast; ring,
      inv_mul_cancel₀ hc, one_smul]

theorem E_other (E F : V →ₗ[K] V) (v : V) (m : ℕ) (hE : E v = 0) (hc : E.comp F = F.comp E) :
    ∀ j, E (rootString F v m j) = 0 := by
  intro j
  induction j with
  | zero => simpa [rs_zero] using hE
  | succ j ih =>
    rw [rs_succ, map_smul, ← LinearMap.comp_apply E F, hc, LinearMap.comp_apply, ih, map_zero,
      smul_zero]

theorem Epow_rs (E F H : V →ₗ[K] V) (v : V) (m : ℕ) (hE : E v = 0) (hv : H v = (m : K) • v)
    (hEF : E.comp F - F.comp E = H) (hHF : H.comp F - F.comp H = (-2 : K) • F) :
    ∀ n j, n ≤ j → j ≤ m → (E ^ n) (rootString F v m j) = rootString F v m (j - n) := by
  intro n
  induction n with
  | zero => intro j _ _; simp
  | succ n ih =>
    intro j hj hjm
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [pow_succ, Module.End.mul_apply, E_rs E F H v m hE hv hEF hHF j' (by omega),
      ih j' (by omega) (by omega)]
    congr 1; omega

theorem Epow_zero (E F H : V →ₗ[K] V) (v : V) (m : ℕ) (hE : E v = 0) (hv : H v = (m : K) • v)
    (hEF : E.comp F - F.comp E = H) (hHF : H.comp F - F.comp H = (-2 : K) • F) :
    ∀ n j, j < n → j ≤ m → (E ^ n) (rootString F v m j) = 0 := by
  intro n j hj hjm
  have h1 : (E ^ (j + 1)) (rootString F v m j) = 0 := by
    rw [pow_succ', Module.End.mul_apply, Epow_rs E F H v m hE hv hEF hHF j j le_rfl hjm,
      Nat.sub_self, rs_zero, hE]
  obtain ⟨t, rfl⟩ : ∃ t, n = t + (j + 1) := ⟨n - (j + 1), by omega⟩
  rw [pow_add, Module.End.mul_apply, h1, map_zero]

omit [CharZero K] in
theorem diag_tmul (A : V →ₗ[K] V) (x y : V) :
    diagonalAction A (x ⊗ₜ[K] y) = A x ⊗ₜ[K] y + x ⊗ₜ[K] A y := by
  simp [diagonalAction, TensorProduct.map_tmul]

omit [CharZero K] in
theorem tmul_self_ne (v : V) (hv : v ≠ 0) : v ⊗ₜ[K] v ≠ 0 := by
  intro h
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K V, φ v ≠ 0 := by
    by_contra hc
    simp only [not_exists, ne_eq, not_not] at hc
    exact hv ((Module.forall_dual_apply_eq_zero_iff K v).mp hc)
  have := congrArg (fun t => TensorProduct.lid K K (TensorProduct.map φ φ t)) h
  simp only [TensorProduct.map_tmul, TensorProduct.lid_tmul, map_zero, smul_eq_mul] at this
  exact hφ (mul_self_eq_zero.mp this)

omit [CharZero K] in
theorem neg_one_pow_sub (k j : ℕ) (hj : j ≤ k) :
    (-1 : K) ^ (k - j) = (-1) ^ k * (-1) ^ j := by
  obtain ⟨t, rfl⟩ : ∃ t, k = j + t := ⟨k - j, by omega⟩
  rw [show j + t - j = t by omega, pow_add]
  have h2 : (-1 : K) ^ j * (-1) ^ j = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨j, rfl⟩
  calc (-1 : K) ^ t = (-1) ^ t * ((-1) ^ j * (-1) ^ j) := by rw [h2, mul_one]
    _ = (-1) ^ j * (-1) ^ t * (-1) ^ j := by ring

end HV503392

open HV503392 in
theorem OMA.solution : type_of% @OMA.S_mo_503392.main := by
  intro K V I _ _ _ _ E i F H v m hv0 hEv hHv hEF hHF hEj k hk
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- nonzero: apply E^k on the left factor
    intro hw
    have h := congrArg (TensorProduct.map ((E i) ^ k) (LinearMap.id : V →ₗ[K] V)) hw
    rw [map_zero, tensorVector, map_sum, Finset.sum_range_succ, Finset.sum_eq_zero] at h
    · rw [zero_add, map_smul, TensorProduct.map_tmul,
        Epow_rs (E i) F H v m (hEv i) hHv hEF hHF k k le_rfl hk, Nat.sub_self, rs_zero,
        LinearMap.id_apply] at h
      exact tmul_self_ne (K := K) v hv0 ((smul_eq_zero.mp h).resolve_left
        (pow_ne_zero _ (by norm_num)))
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [map_smul, TensorProduct.map_tmul,
        Epow_zero (E i) F H v m (hEv i) hHv hEF hHF k j hj (by omega),
        TensorProduct.zero_tmul, smul_zero]
  · intro l
    by_cases hl : l = i
    · subst hl
      rw [tensorVector, map_sum]
      simp only [map_smul, diag_tmul, smul_add]
      rw [Finset.sum_add_distrib]
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0
        simp [rs_zero, hEv l]
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hA : ∑ x ∈ Finset.range (k' + 1 + 1), (-1 : K) ^ x •
            ((E l) (rootString F v m x) ⊗ₜ[K] rootString F v m (k' + 1 - x)) =
            ∑ x ∈ Finset.range (k' + 1), (-1 : K) ^ (x + 1) •
            (rootString F v m x ⊗ₜ[K] rootString F v m (k' - x)) := by
          rw [Finset.sum_range_succ', rs_zero, hEv l, TensorProduct.zero_tmul, smul_zero,
            add_zero]
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_range] at hj
          rw [E_rs (E l) F H v m (hEv l) hHv hEF hHF j (by omega),
            show k' + 1 - (j + 1) = k' - j by omega]
        have hB : ∑ x ∈ Finset.range (k' + 1 + 1), (-1 : K) ^ x •
            (rootString F v m x ⊗ₜ[K] (E l) (rootString F v m (k' + 1 - x))) =
            ∑ x ∈ Finset.range (k' + 1), (-1 : K) ^ x •
            (rootString F v m x ⊗ₜ[K] rootString F v m (k' - x)) := by
          rw [Finset.sum_range_succ, Nat.sub_self, rs_zero, hEv l, TensorProduct.tmul_zero,
            smul_zero, add_zero]
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_range] at hj
          rw [show k' + 1 - j = (k' - j) + 1 by omega,
            E_rs (E l) F H v m (hEv l) hHv hEF hHF (k' - j) (by omega)]
        rw [hA, hB, ← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro j _
        rw [← add_smul, show ((-1 : K) ^ (j + 1) + (-1) ^ j) = 0 by ring, zero_smul]
    · rw [tensorVector, map_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [map_smul, diag_tmul, E_other (E l) F v m (hEv l) (hEj l hl),
        E_other (E l) F v m (hEv l) (hEj l hl), TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, add_zero, smul_zero]
  · rw [tensorVector, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [map_smul, diag_tmul, H_rs F H v m hHv hHF, H_rs F H v m hHv hHF,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul, smul_smul, smul_smul]
    congr 1
    push_cast [Nat.cast_sub (show j ≤ k by omega)]
    ring
  · rw [tensorVector, map_sum, Finset.smul_sum]
    simp only [map_smul, TensorProduct.comm_tmul]
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega, smul_smul,
      neg_one_pow_sub k j (by omega)]
