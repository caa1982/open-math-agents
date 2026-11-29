import OMAStatements.S_mo_322204
import Mathlib

open OMA.S_mo_322204

def mo322204_E (ι : Type) : Type := ι → ℝ

open Matrix in
theorem mo322204_key {ι : Type} [Fintype ι] [DecidableEq ι] (H S : Matrix ι ι ℝ)
    (hH : H.PosDef) (hS : Sᵀ = S) (e : ι → ℝ) (he : 0 < e ⬝ᵥ (S *ᵥ e)) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ v : ι → ℝ, v ≠ 0 ∧ (S * H) *ᵥ v = μ • v := by
  have hHt : Hᵀ = H := by
    have := hH.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact he0 (funext fun i => (IsEmpty.false i).elim)
  let i1 : NormedAddCommGroup (mo322204_E ι) := H.toNormedAddCommGroup hH
  let i2 : InnerProductSpace ℝ (mo322204_E ι) := H.toInnerProductSpace hH.posSemidef
  have : FiniteDimensional ℝ (mo322204_E ι) := inferInstanceAs (FiniteDimensional ℝ (ι → ℝ))
  have : Nontrivial (mo322204_E ι) := inferInstanceAs (Nontrivial (ι → ℝ))
  let T : mo322204_E ι →ₗ[ℝ] mo322204_E ι := Matrix.mulVecLin (S * H)
  have hinner : ∀ x y : mo322204_E ι, (inner ℝ x y : ℝ) =
      (H *ᵥ (y : ι → ℝ)) ⬝ᵥ (x : ι → ℝ) := by
    intro x y; rfl
  have hsym : ∀ a b : ι → ℝ, (H *ᵥ b) ⬝ᵥ ((S * H) *ᵥ a) = (H *ᵥ ((S * H) *ᵥ b)) ⬝ᵥ a := by
    intro a b
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, dotProduct_comm _ a,
      mulVec_mulVec, mulVec_mulVec, transpose_mul, hHt, hS, Matrix.mul_assoc]
  have hT : T.IsSymmetric := by
    intro x y
    rw [hinner, hinner]
    exact hsym x y
  have hE := hT.hasEigenvalue_iSup_of_finiteDimensional
  set μ := ⨆ x : { x : mo322204_E ι // x ≠ 0 }, RCLike.re (inner ℝ (T x) (x : mo322204_E ι)) /
    ‖(x : mo322204_E ι)‖ ^ 2 with hμdef
  have hdet : IsUnit H.det := isUnit_iff_ne_zero.2 hH.det_pos.ne'
  set wv : ι → ℝ := H⁻¹ *ᵥ e with hwv
  have hHw : H *ᵥ wv = e := by rw [hwv, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hwv0 : wv ≠ 0 := by
    intro h; rw [h, mulVec_zero] at hHw; exact he0 hHw.symm
  let w : mo322204_E ι := wv
  have hw0 : w ≠ 0 := hwv0
  have hRw : 0 < RCLike.re (inner ℝ (T w) w) / ‖w‖ ^ 2 := by
    have h1 : RCLike.re (inner ℝ (T w) w) = e ⬝ᵥ (S *ᵥ e) := by
      show (H *ᵥ wv) ⬝ᵥ ((S * H) *ᵥ wv) = _
      rw [← mulVec_mulVec, hHw]
    rw [h1]
    have : 0 < ‖w‖ := norm_pos_iff.2 hw0
    positivity
  let T' := LinearMap.toContinuousLinearMap T
  have hbdd : BddAbove (Set.range fun x : { x : mo322204_E ι // x ≠ 0 } =>
      RCLike.re (inner ℝ (T x) (x : mo322204_E ι)) / ‖(x : mo322204_E ι)‖ ^ 2) := by
    refine ⟨‖T'‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h := T'.rayleighQuotient_le_norm (x : mo322204_E ι)
    have h2 : T'.rayleighQuotient x =
        RCLike.re (inner ℝ (T x) (x : mo322204_E ι)) / ‖(x : mo322204_E ι)‖ ^ 2 :=
      rfl
    show RCLike.re (inner ℝ (T x) (x : mo322204_E ι)) / ‖(x : mo322204_E ι)‖ ^ 2 ≤ ‖T'‖
    rw [← h2]
    exact le_trans (le_abs_self _) h
  have hμ : 0 < μ := lt_of_lt_of_le hRw (le_ciSup hbdd ⟨w, hw0⟩)
  obtain ⟨v, hv⟩ := hE.exists_hasEigenvector
  refine ⟨μ, hμ, v, hv.2, ?_⟩
  have := Module.End.mem_eigenspace_iff.1 hv.1
  exact this

open Matrix in
/-- The asked possibility does not occur: `J = S * H` with `S = diag(-I, I)`, and `J` is
self-adjoint for the inner product given by the positive definite `H`. Its largest Rayleigh
quotient for that inner product is an eigenvalue, and it is positive (test vector `H⁻¹ e` with
`e` a basis vector of the second block, using `n > 0`). So `J` always has a positive real
eigenvalue. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322204.main) := by
  rintro ⟨m, n, hm, hn, A, B, D, hH, hspec⟩
  classical
  let d : Fin m ⊕ Fin n → ℝ := Sum.elim (fun _ => -1) (fun _ => 1)
  let S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Matrix.diagonal d
  have hJ : Matrix.fromBlocks (-A) (-B) B.transpose D = S * Matrix.fromBlocks A B B.transpose D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [S, d, Matrix.diagonal_mul]
  let e : Fin m ⊕ Fin n → ℝ := Pi.single (Sum.inr ⟨0, hn⟩) 1
  have he : 0 < e ⬝ᵥ (S *ᵥ e) := by
    simp [S, e, d, Matrix.mulVec_diagonal, dotProduct, Pi.single_apply]
  obtain ⟨μ, hμ, v, hv0, hv⟩ := mo322204_key _ S hH (Matrix.diagonal_transpose d) e he
  rw [← hJ] at hv
  set J := Matrix.fromBlocks (-A) (-B) B.transpose D
  have hmem : (μ : ℂ) ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun i => (v i : ℂ), ?_, ?_⟩
    · intro h
      apply hv0
      funext i
      have := congrFun h i
      simpa using this
    · rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      funext i
      have h1 := congrFun hv i
      have h2 : ((J.map (algebraMap ℝ ℂ)) *ᵥ fun i => (v i : ℂ)) i = ((J *ᵥ v) i : ℂ) := by
        simp [Matrix.mulVec, dotProduct]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [h2, h1]
      simp
  have := hspec _ hmem
  simp at this
  linarith
