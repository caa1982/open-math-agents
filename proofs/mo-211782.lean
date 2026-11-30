import OMAStatements.S_mo_211782
import Mathlib

open OMA.S_mo_211782

theorem OMA.solution : type_of% @OMA.S_mo_211782.main := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : (1.7 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> simp [radius] <;> nlinarith
  · fin_cases i <;> fin_cases j <;> simp [center, radius] at hij ⊢ <;> ring_nf <;> nlinarith
