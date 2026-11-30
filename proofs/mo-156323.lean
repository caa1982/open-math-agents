import OMAStatements.S_mo_156323
import Mathlib

open OMA.S_mo_156323
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_156323.main := by
  intro n r D B C A hA x hx
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have hx2 : (1 : ℂ) - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  set z : ℂ := (1 - x)⁻¹ with hzdef
  have hz : (x - 1) * z = -1 := by rw [hzdef]; field_simp; ring
  have hz' : (x - 1)⁻¹ = -z := by
    rw [hzdef, ← neg_sub, inv_neg]
  set S : Matrix (Fin r) (Fin r) ℂ := ∑ j ∈ Finset.range r, (z • A) ^ j with hSdef
  set E : Matrix (Fin r) (Fin r) ℂ := scalar (Fin r) x - (1 - A) with hEdef
  set F : Matrix (Fin r) (Fin r) ℂ := (x - 1)⁻¹ • S with hFdef
  have hE : E = (x - 1) • (1 - z • A) := by
    ext i j
    simp only [hEdef, Matrix.sub_apply, Matrix.smul_apply, scalar_apply, diagonal_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> linear_combination (A i j) * hz
  have hEF : E * F = 1 := by
    rw [hE, hFdef, smul_mul_smul_comm, mul_inv_cancel₀ hx1, one_smul, hSdef,
      mul_neg_geom_sum, smul_pow, hA, smul_zero, sub_zero]
  let _ : Invertible E := invertibleOfRightInverse E F hEF
  have hdetE : E.det = (x - 1) ^ r := by
    have hN : IsNilpotent (-A) := ⟨r, by rw [neg_pow, hA, mul_zero]⟩
    have hcp : (-A).charpoly = Polynomial.X ^ r := by
      have := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hN
      rw [Fintype.card_fin] at this
      exact sub_eq_zero.mp this.eq_zero
    have h1 := Matrix.eval_charpoly (-A) (x - 1)
    rw [hcp, Polynomial.eval_pow, Polynomial.eval_X] at h1
    rw [h1, hEdef, map_sub, map_one]
    congr 1
    abel
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
  have hblock : scalar (Fin n ⊕ Fin r) x - splitMatrix D B C A =
      fromBlocks (scalar (Fin n) x - D) (-B) C E := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [splitMatrix, hEdef, scalar_apply, diagonal_apply]
  rw [hblock, det_fromBlocks₂₂, hdetE]
  congr 1
  rw [show (⅟E : Matrix (Fin r) (Fin r) ℂ) = F from rfl, hFdef, hz', neg_smul, pathMatrix,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, sub_sub, hSdef]
