import OMAStatements.S_mo_358444
import Mathlib

open OMA.S_mo_358444

theorem OMA.solution : type_of% @OMA.S_mo_358444.main := by
  have hR : ∀ t, restriction t = !![-2*t, 4-2*t; 4-2*t, -8] := by
    intro t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [restriction, basis, scaledPotential, Matrix.mul_apply, Fin.sum_univ_three,
        Fin.sum_univ_two] <;> ring
  refine ⟨?_, fun t hd => ?_, ?_⟩
  · rw [hR]
    simp [Matrix.det_fin_two]
  · have hd' : -t ^ 2 + 8 * t - 4 ≠ 0 := hd
    have h2 : -4 + t * 8 - t ^ 2 ≠ 0 := by contrapose! hd'; linarith
    have h3 : -16 + t * 32 - t ^ 2 * 4 ≠ 0 := by contrapose! hd'; linarith
    have hinv : (restriction t)⁻¹ =
        (4 * denominator t)⁻¹ • !![-8, -(4-2*t); -(4-2*t), -2*t] := by
      apply Matrix.inv_eq_right_inv
      rw [hR]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, denominator] <;> field_simp <;> ring_nf <;> field_simp <;> ring
    rw [hinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [transition, basis, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three,
        denominator, Matrix.vecMul, dotProduct, Matrix.transpose_apply] <;> field_simp <;> ring_nf <;> field_simp <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [transition, denominator] <;> norm_num
