import OMAStatements.S_mo_307402
import Mathlib

open OMA.S_mo_307402
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_307402.main := by
  refine ⟨fun n A B D c hD => ?_, ?_⟩
  · have hup : ∀ i j : Fin n, upperIndex i j = upperIndex j i := by
      intro i j
      unfold upperIndex
      by_cases h1 : i ≤ j <;> by_cases h2 : j ≤ i
      · have : i = j := le_antisymm h1 h2
        subst this; rfl
      · rw [dif_pos h1, dif_neg h2]
      · rw [dif_neg h1, dif_pos h2]
      · exact absurd (le_total i j) (by tauto)
    have hsym : ∀ u : Upper n → ℝ, (unpack u).IsSymm := by
      intro u
      exact Matrix.IsSymm.ext (fun i j => by simp only [unpack]; rw [hup])
    have hpu : ∀ u : Upper n → ℝ, pack (unpack u) = u := by
      intro u; funext p
      obtain ⟨⟨i, j⟩, h⟩ := p
      simp only [pack, unpack, upperIndex]
      rw [dif_pos h]
    have hup2 : ∀ X : Mat n, X.IsSymm → unpack (pack X) = X := by
      intro X hX; funext i j
      simp only [unpack, pack, upperIndex]
      split_ifs with h
      · rfl
      · exact hX.apply i j
    have hadd : ∀ X Y : Mat n, applyEquation A B c (X + Y) =
        applyEquation A B c X + applyEquation A B c Y := by
      intro X Y
      simp only [applyEquation, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add, smul_add]
      abel
    have hsmul : ∀ (a : ℝ) (X : Mat n), applyEquation A B c (a • X) =
        a • applyEquation A B c X := by
      intro a X
      simp only [applyEquation, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul, smul_add]
      rw [smul_comm a c X]
    let Φ : (Upper n → ℝ) →ₗ[ℝ] (Upper n → ℝ) :=
      { toFun := fun u => pack (applyEquation A B c (unpack u))
        map_add' := fun u v => by
          show pack (applyEquation A B c (unpack u + unpack v)) = _
          rw [hadd]; rfl
        map_smul' := fun a u => by
          show pack (applyEquation A B c (a • unpack u)) = _
          rw [hsmul]; rfl }
    have hmv : ∀ u, (compressed A B c).mulVec u = pack (applyEquation A B c (unpack u)) := by
      intro u
      have : compressed A B c = LinearMap.toMatrix' Φ := rfl
      rw [this, LinearMap.toMatrix'_mulVec]
      rfl
    have hLs : ∀ X : Mat n, X.IsSymm → (applyEquation A B c X).IsSymm := by
      intro X hX
      unfold applyEquation
      show (A * X * B + (A * X * B)ᵀ + c • X)ᵀ = _
      rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_transpose,
        Matrix.transpose_smul, hX.eq]
      abel
    refine ⟨fun u => ⟨hsym u, hpu u, ?_⟩, hup2⟩
    rw [hmv]
    constructor
    · intro h; rw [h]
    · intro h
      rw [← hup2 _ (hLs _ (hsym u)), h, hup2 _ hD]
  · have hA : (sampleA).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x hx => ?_⟩
      · unfold Matrix.IsHermitian
        ext i j; fin_cases i <;> fin_cases j <;> simp [sampleA]
      · have h : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
          by_contra hc; push_neg at hc; apply hx
          funext i; fin_cases i <;> simp [hc.1, hc.2]
        simp [sampleA, dotProduct, mulVec, Fin.sum_univ_two, Matrix.diagonal]
        rcases h with h | h
        · have := lt_of_le_of_ne (sq_nonneg (x 0)) (Ne.symm (pow_ne_zero 2 h))
          nlinarith [sq_nonneg (x 1)]
        · have := lt_of_le_of_ne (sq_nonneg (x 1)) (Ne.symm (pow_ne_zero 2 h))
          nlinarith [sq_nonneg (x 0)]
    have hB : (sampleB).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x hx => ?_⟩
      · unfold Matrix.IsHermitian
        ext i j; fin_cases i <;> fin_cases j <;> simp [sampleB]
      · have h : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
          by_contra hc; push_neg at hc; apply hx
          funext i; fin_cases i <;> simp [hc.1, hc.2]
        simp [sampleB, dotProduct, mulVec, Fin.sum_univ_two]
        rcases h with h | h
        · have := lt_of_le_of_ne (sq_nonneg (x 0)) (Ne.symm (pow_ne_zero 2 h))
          nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
        · have := lt_of_le_of_ne (sq_nonneg (x 1)) (Ne.symm (pow_ne_zero 2 h))
          nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]
    refine ⟨hA, hB, fun t => ?_, fun t => ?_, ?_, ?_, ?_, ?_⟩
    · have : (sampleA - t • 1).det = (t - 1) * (t - 2) := by
        rw [Matrix.det_fin_two]; simp [sampleA]; ring
      rw [this, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    · have : (sampleB - t • 1).det = (t - 4) * (t - 14) := by
        rw [Matrix.det_fin_two]; simp [sampleB]; ring
      rw [this, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num
    · exact Matrix.IsSymm.ext (fun i j => by
        fin_cases i <;> fin_cases j <;> simp [sampleX])
    · intro h
      have := congrFun (congrFun h 0) 0
      simp [sampleX] at this
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [applyEquation, sampleA, sampleB, sampleX, Matrix.mul_apply, Fin.sum_univ_two] <;>
        norm_num
