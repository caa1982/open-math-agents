import OMAStatements.S_mo_381732
import Mathlib

open OMA.S_mo_381732

theorem OMA.solution : type_of% @OMA.S_mo_381732.main := by
  intro n hn
  refine ⟨fun x y hx hy => Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hy i), ?_⟩
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  refine ⟨Pi.single i0 1, Pi.single i1 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; simp only [Pi.single_apply]; split_ifs <;> norm_num
  · intro i; simp only [Pi.single_apply]; split_ifs <;> norm_num
  · simp [dot, Pi.single_apply]
  · simp [dot, Pi.single_apply]
  · simp [dot, Pi.single_apply, hne, Ne.symm hne]
