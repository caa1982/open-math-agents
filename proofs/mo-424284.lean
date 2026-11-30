import OMAStatements.S_mo_424284
import Mathlib

open OMA.S_mo_424284

theorem OMA.solution : type_of% @OMA.S_mo_424284.main := by
  intro f
  have h : ∀ m : ZMod 3, (∑ n : ZMod 3, f m * f (m + n)) = f m * ∑ n : ZMod 3, f n := by
    intro m
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft m) _ _ (fun _ => rfl)
  simp_rw [h]
  rw [← Finset.sum_mul, sq]
