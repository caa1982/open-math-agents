import OMAStatements.S_mo_267858
import Mathlib

open OMA.S_mo_267858
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_267858.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [mass, damping]
  · rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [stiffness]
    · intro x
      simp [stiffness, dotProduct, mulVec, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0 - x 1)]
  · intro i; fin_cases i <;> simp [stiffness, Fin.sum_univ_two]
  · rintro ⟨P, ⟨T, hT, hM⟩, -, ⟨S, hS, hK⟩⟩
    have e1 := congrFun (congrFun hM 0) 0
    have e2 := congrFun (congrFun hM 1) 0
    have e3 := congrFun (congrFun hK 0) 0
    have e4 := congrFun (congrFun hK 1) 0
    simp [mass, stiffness, Matrix.mul_apply, Fin.sum_univ_two, hT, hS] at e1 e2 e3 e4
    have hdet : (P : ComplexMatrix).det ≠ 0 := by
      have := P.isUnit.map Matrix.detMonoidHom
      exact this.ne_zero
    rw [Matrix.det_fin_two] at hdet
    apply hdet
    have ha : (P : ComplexMatrix) 0 0 = 0 ∧ (P : ComplexMatrix) 1 0 = 0 := by
      by_cases h0 : (P : ComplexMatrix) 0 0 = 0
      · refine ⟨h0, ?_⟩
        rw [h0] at e3 e4
        linear_combination -e3
      · have ht : T 0 0 = 1 := by
          have : (P : ComplexMatrix) 0 0 * (T 0 0 - 1) = 0 := by linear_combination -e1
          rcases mul_eq_zero.1 this with h | h
          · exact absurd h h0
          · linear_combination h
        rw [ht] at e2
        have hb : (P : ComplexMatrix) 1 0 = 0 := by linear_combination e2
        rw [hb] at e4
        exact absurd (by linear_combination -e4) h0
    rw [ha.1, ha.2]; ring
