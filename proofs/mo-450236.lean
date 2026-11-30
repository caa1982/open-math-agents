import OMAStatements.S_mo_450236
import Mathlib

open OMA.S_mo_450236

theorem OMA.solution : type_of% @OMA.S_mo_450236.main := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hdot : ∀ i j, dot i j = (∑ k, vertices i k * vertices j k) / 3 := by
    intro i j
    simp only [dot, unitVertex]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [div_mul_div_comm, hs]
  have harc : 0 < Real.arccos (-1 / 3) := Real.arccos_pos.2 (by norm_num)
  refine ⟨fun i => ?_, one_div_pos.2 harc, fun i j hij => ?_⟩
  · rw [hdot]
    fin_cases i <;> norm_num [vertices, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · have hd : dot i j = -1 / 3 := by
      rw [hdot]
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | norm_num [vertices, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine ⟨hd, ?_⟩
    rw [hd, radius]
    exact one_div_mul_cancel harc.ne'
