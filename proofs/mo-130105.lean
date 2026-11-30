import OMAStatements.S_mo_130105
import Mathlib

open OMA.S_mo_130105

theorem OMA.solution : type_of% @OMA.S_mo_130105.main := by
  rintro n x y ⟨j, hj, ho⟩
  have hx := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)
  have hy := Finset.add_sum_erase Finset.univ y (Finset.mem_univ j)
  have he : ∑ i ∈ Finset.univ.erase j, x i = ∑ i ∈ Finset.univ.erase j, y i :=
    Finset.sum_congr rfl fun i hi => ho i (Finset.ne_of_mem_erase hi)
  omega
