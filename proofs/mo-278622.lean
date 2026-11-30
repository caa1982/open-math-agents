import OMAStatements.S_mo_278622
import Mathlib

open OMA.S_mo_278622

open Polynomial

theorem hv_succ_pos (b₀ b₁ : ℝ) (u : ℕ) : 0 < success b₀ b₁ u ∧ success b₀ b₁ u < 1 := by
  unfold success
  have h := Real.exp_pos (-(b₀ + b₁ * u))
  constructor
  · positivity
  · rw [div_lt_one (by linarith)]; linarith

theorem hv_trans_nonneg (M : ℕ) (b₀ b₁ : ℝ) (u v : ℕ) : 0 ≤ transition M b₀ b₁ u v := by
  unfold transition
  have := hv_succ_pos b₀ b₁ u
  split_ifs
  · exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg this.1.le _))
      (pow_nonneg (by linarith) _)
  · exact le_refl 0

theorem hv_trans_zero (M : ℕ) (b₀ b₁ : ℝ) (u v : ℕ) (h : v < u) :
    transition M b₀ b₁ u v = 0 := by
  unfold transition; rw [if_neg (by omega)]

theorem hv_trans_row (M : ℕ) (b₀ b₁ : ℝ) (u : ℕ) (hu : u ≤ M) :
    ∑ v ∈ Finset.range (M + 1), transition M b₀ b₁ u v = 1 := by
  have hM : M + 1 = u + (M - u + 1) := by omega
  rw [hM, Finset.sum_range_add]
  rw [Finset.sum_eq_zero (fun v hv => hv_trans_zero M b₀ b₁ u v (Finset.mem_range.1 hv)),
    zero_add]
  have h : ∀ k ∈ Finset.range (M - u + 1), transition M b₀ b₁ u (u + k) =
      success b₀ b₁ u ^ k * (1 - success b₀ b₁ u) ^ (M - u - k) * ((M - u).choose k : ℝ) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    unfold transition
    rw [if_pos (by omega)]
    have e1 : u + k - u = k := by omega
    have e2 : M - (u + k) = M - u - k := by omega
    rw [e1, e2]; ring
  rw [Finset.sum_congr rfl h, ← add_pow]
  simp

theorem hv_mass_nonneg (M : ℕ) (b₀ b₁ : ℝ) : ∀ t v, 0 ≤ mass M b₀ b₁ t v := by
  intro t
  induction t with
  | zero => intro v; simp only [mass]; split_ifs <;> norm_num
  | succ t ih =>
    intro v; simp only [mass]
    exact Finset.sum_nonneg (fun u _ => mul_nonneg (ih u) (hv_trans_nonneg M b₀ b₁ u v))

theorem hv_mass_ext (M : ℕ) (b₀ b₁ : ℝ) (t v N : ℕ) (hv : v < N) :
    mass M b₀ b₁ (t + 1) v =
      ∑ u ∈ Finset.range N, mass M b₀ b₁ t u * transition M b₀ b₁ u v := by
  simp only [mass]
  apply Finset.sum_subset
  · intro u hu; simp only [Finset.mem_range] at hu ⊢; omega
  · intro u hu hu'
    simp only [Finset.mem_range] at hu hu'
    rw [hv_trans_zero M b₀ b₁ u v (by omega), mul_zero]

theorem hv_mass_sum (M : ℕ) (b₀ b₁ : ℝ) :
    ∀ t, ∑ v ∈ Finset.range (M + 1), mass M b₀ b₁ t v = 1 := by
  intro t
  induction t with
  | zero => simp [mass]
  | succ t ih =>
    rw [Finset.sum_congr rfl
      (fun v hv => hv_mass_ext M b₀ b₁ t v (M + 1) (Finset.mem_range.1 hv)), Finset.sum_comm]
    rw [← ih]
    apply Finset.sum_congr rfl
    intro u hu
    rw [← Finset.mul_sum, hv_trans_row M b₀ b₁ u (by simp only [Finset.mem_range] at hu; omega),
      mul_one]

theorem hv_binary (P : ℝ[X]) (hP : P.Monic) (hd : 0 < P.natDegree) :
    ∀ t, (binaryRun P t).1 = X ^ t %ₘ P ∧
      (binaryRun P t).2 = (if t = 0 then 0 else t.log2 + 1) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases t with _ | t
    · rw [binaryRun]
      refine ⟨?_, rfl⟩
      rw [pow_zero]
      refine ((modByMonic_eq_self_iff hP).2 ?_).symm
      rw [degree_one]
      exact natDegree_pos_iff_degree_pos.mp hd
    · rw [binaryRun]
      obtain ⟨h1, h2⟩ := ih ((t + 1) / 2) (by omega)
      dsimp only
      rw [h1, h2]
      constructor
      · apply modByMonic_eq_of_dvd_sub hP
        have e : (X : ℝ[X]) ^ (t + 1) = (X ^ ((t + 1) / 2)) ^ 2 * X ^ ((t + 1) % 2) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [e]
        have hdv : P ∣ (X ^ ((t + 1) / 2) %ₘ P) - X ^ ((t + 1) / 2) := by
          have := modByMonic_add_div ((X : ℝ[X]) ^ ((t + 1) / 2)) P
          exact ⟨-((X : ℝ[X]) ^ ((t + 1) / 2) /ₘ P), by linear_combination this⟩
        rw [show (X ^ ((t + 1) / 2) %ₘ P) ^ 2 * X ^ ((t + 1) % 2) -
            (X ^ ((t + 1) / 2)) ^ 2 * X ^ ((t + 1) % 2) =
            ((X ^ ((t + 1) / 2) %ₘ P) - X ^ ((t + 1) / 2)) *
              (((X ^ ((t + 1) / 2) %ₘ P) + X ^ ((t + 1) / 2)) * X ^ ((t + 1) % 2)) by ring]
        exact dvd_mul_of_dvd_left hdv _
      · rw [Nat.log2_def (t + 1)]
        rcases t with _ | t
        · simp
        · have h3 : (t + 1 + 1) / 2 ≠ 0 := by omega
          rw [if_neg h3, if_neg (by omega), if_pos (by omega)]

theorem OMA.solution : type_of% @OMA.S_mo_278622.main := by
  intro M m hm b₀ b₁ t
  refine ⟨hv_mass_nonneg M b₀ b₁ t, hv_mass_sum M b₀ b₁ t, ?_⟩
  intro P R
  set T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of (fun i j => transition M b₀ b₁ i j) with hTdef
  have hT : T.IsUpperTriangular := by
    intro i j hij
    simp only [hTdef, Matrix.of_apply]
    exact hv_trans_zero M b₀ b₁ _ _ hij
  have hchar : T.charpoly = P := by
    rw [Matrix.charpoly_of_isUpperTriangular T hT]
    show ∏ i : Fin (m + 1), (X - C (T i i)) =
      ∏ u : Fin (m + 1), (X - C ((1 - success b₀ b₁ u) ^ (M - u.val)))
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have := i.isLt
    have hi : (i : ℕ) ≤ M := by omega
    simp [hTdef, transition, hi]
  have hmon : P.Monic := hchar ▸ T.charpoly_monic
  have hdeg : P.natDegree = m + 1 := by
    rw [← hchar, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hbin := hv_binary P hmon (by omega) t
  have hR : R = X ^ t %ₘ P := hbin.1
  have hP1 : P ≠ 1 := by intro h; rw [h] at hdeg; simp at hdeg
  have hRdeg : R.natDegree < m + 1 := by
    rw [hR, ← hdeg]; exact natDegree_modByMonic_lt _ hmon hP1
  refine ⟨by omega, ?_, hbin.2⟩
  have hpow : ∀ s (v : Fin (m + 1)), (T ^ s) 0 v = mass M b₀ b₁ s v := by
    intro s
    induction s with
    | zero =>
      intro v
      rw [pow_zero, Matrix.one_apply]
      simp only [mass]
      by_cases hv : (v : ℕ) = 0
      · rw [if_pos hv, if_pos (Fin.ext hv.symm)]
      · rw [if_neg hv, if_neg (fun h => hv (by rw [← h]; rfl))]
    | succ s ih =>
      intro v
      rw [pow_succ, Matrix.mul_apply]
      simp_rw [ih]
      rw [hv_mass_ext M b₀ b₁ s v (m + 1) v.isLt]
      simp only [hTdef, Matrix.of_apply]
      exact Fin.sum_univ_eq_sum_range (fun u => mass M b₀ b₁ s u * transition M b₀ b₁ u v) (m + 1)
  have hCH : aeval T P = 0 := hchar ▸ Matrix.aeval_self_charpoly T
  have key : T ^ t = ∑ j ∈ Finset.range (m + 1), R.coeff j • T ^ j := by
    rw [← aeval_eq_sum_range' hRdeg, hR, aeval_modByMonic_eq_self_of_root hCH, aeval_X_pow]
  have h := congrArg (fun A => A 0 (Fin.last m)) key
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hpow, Fin.val_last] at h
  exact h
