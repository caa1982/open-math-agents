import OMAStatements.S_mo_218699
import Mathlib

open OMA.S_mo_218699

theorem OMA.solution : type_of% @OMA.S_mo_218699.main := by
  intro Q
  refine ⟨fun k => ?_, fun k => by ring⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' Q, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, pow_succ (1 / 2 : ℝ) k, mul_smul]
    congr 1
    funext i
    fin_cases i <;> simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
