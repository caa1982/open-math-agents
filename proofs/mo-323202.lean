import OMAStatements.S_mo_323202
import Mathlib

open OMA.S_mo_323202
open Matrix

theorem hv_mdl_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℝ) (hN : N.det ≠ 0)
    (u v : ι → ℝ) : (N - vecMulVec u v).det = N.det - v ⬝ᵥ (N.adjugate *ᵥ u) := by
  have hU : IsUnit N.det := isUnit_iff_ne_zero.2 hN
  have key : N - vecMulVec u v =
      N * (1 - (N⁻¹ * replicateCol (Fin 1) u) * replicateRow (Fin 1) v) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hU, Matrix.one_mul, Matrix.vecMulVec_eq (ι := Fin 1)]
    rfl
  rw [key, det_mul, det_one_sub_mul_comm,
    det_unique (1 - replicateRow (Fin 1) v * (N⁻¹ * replicateCol (Fin 1) u))]
  have h1 : (replicateRow (Fin 1) v * (N⁻¹ * replicateCol (Fin 1) u)) default default =
      v ⬝ᵥ (N⁻¹ *ᵥ u) := by
    simp [Matrix.mul_apply, dotProduct, mulVec, Finset.mul_sum]
  rw [Matrix.sub_apply, Matrix.one_apply_eq, h1, inv_def, Ring.inverse_eq_inv',
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  field_simp

theorem hv_mdl {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (u v : ι → ℝ) :
    (M - vecMulVec u v).det = M.det - v ⬝ᵥ (M.adjugate *ᵥ u) := by
  let F : ℝ → ℝ := fun t => ((M + t • (1 : Matrix ι ι ℝ)) - vecMulVec u v).det -
    ((M + t • (1 : Matrix ι ι ℝ)).det - v ⬝ᵥ ((M + t • (1 : Matrix ι ι ℝ)).adjugate *ᵥ u))
  have hA : Continuous fun t : ℝ => M + t • (1 : Matrix ι ι ℝ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hc : Continuous F :=
    ((hA.sub continuous_const).matrix_det).sub (hA.matrix_det.sub
      (continuous_const.dotProduct (hA.matrix_adjugate.matrix_mulVec continuous_const)))
  have hZ : {t : ℝ | (M + t • (1 : Matrix ι ι ℝ)).det = 0}.Finite := by
    have e : ∀ t : ℝ, (M + t • (1 : Matrix ι ι ℝ)).det = (-M).charpoly.eval t := by
      intro t
      rw [eval_charpoly]
      congr 1
      ext i j
      by_cases h : i = j <;> simp [h, Matrix.scalar_apply, add_comm]
    simp_rw [e]
    exact Polynomial.finite_setOfPred_isRoot (charpoly_monic _).ne_zero
  have hsub : {t : ℝ | (M + t • (1 : Matrix ι ι ℝ)).det = 0}ᶜ ⊆ {t | F t = 0} := by
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at ht
    simp only [Set.mem_ofPred_eq, F]
    rw [hv_mdl_inv _ ht]
    ring
  have hcl : IsClosed {t | F t = 0} := isClosed_eq hc continuous_const
  have hD := hZ.countable.dense_compl ℝ
  have h0 : (0:ℝ) ∈ {t | F t = 0} :=
    hcl.closure_subset_iff.2 hsub (hD.closure_eq ▸ Set.mem_univ 0)
  simp only [Set.mem_ofPred_eq, F, zero_smul, add_zero] at h0
  linarith

theorem hv_rank1 {n : ℕ} (X : Mat n) (hX : vanishingTwoMinors X) :
    ∃ b c : Fin n → ℝ, X = vecMulVec b c := by
  by_cases h : ∃ i j, X i j ≠ 0
  · obtain ⟨i0, j0, h0⟩ := h
    refine ⟨fun i => X i j0, fun j => X i0 j / X i0 j0, ?_⟩
    ext i j
    simp only [vecMulVec, of_apply]
    have := hX i i0 j j0
    field_simp
    linear_combination this
  · push Not at h
    exact ⟨0, 0, by ext i j; simp [h i j, vecMulVec]⟩

theorem OMA.solution : type_of% @OMA.S_mo_323202.main := by
  refine ⟨fun n A hA => ?_, fun n O hO k r hr => ?_⟩
  · have key : ∀ (b c : Fin n → ℝ) (s : Finset (Fin n)),
        (principal (A - vecMulVec b c) s).det =
          (principal A s).det - cofactorSum A (vecMulVec b c) s := by
      intro b c s
      have hsub : principal (A - vecMulVec b c) s =
          principal A s - vecMulVec (fun i : s => b i) (fun j : s => c j) := by
        ext i j; simp [principal, vecMulVec]
      rw [hsub, hv_mdl]
      congr 1
      simp only [cofactorSum, dotProduct, mulVec, vecMulVec, of_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    constructor
    · rintro ⟨b, c, h⟩
      refine ⟨vecMulVec b c, fun i k j l => by simp only [vecMulVec, of_apply]; ring,
        fun s => ?_⟩
      have := h s
      rw [key] at this
      linarith
    · rintro ⟨X, hX, hs⟩
      obtain ⟨b, c, rfl⟩ := hv_rank1 X hX
      exact ⟨b, c, fun s => by rw [key]; linarith [hs s]⟩
  · intro A
    have hB : A - vecMulVec (fun i => (r - r⁻¹) * O i k) (fun j => if j = k then 1 else 0) =
        O * diagonal (oneScale k r⁻¹) := by
      ext i j
      by_cases h : j = k
      · subst h; simp [A, vecMulVec, oneScale]; ring
      · simp [A, vecMulVec, oneScale, h]
    have hInv : A⁻¹ = diagonal (oneScale k r⁻¹) * Oᵀ := by
      apply Matrix.inv_eq_left_inv
      simp only [A]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ, hO, Matrix.one_mul, diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst h; by_cases h2 : i = k <;> simp [oneScale, h2, hr]
      · simp [h]
    rw [hB, hInv]
    intro s
    rw [show diagonal (oneScale k r⁻¹) * Oᵀ = (O * diagonal (oneScale k r⁻¹))ᵀ by
      rw [transpose_mul, diagonal_transpose]]
    simp only [principal, ← transpose_submatrix, det_transpose]
