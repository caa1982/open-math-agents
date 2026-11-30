import OMAStatements.S_mo_456891
import Mathlib

open OMA.S_mo_456891

theorem OMA.solution : type_of% @OMA.S_mo_456891.main := by
  intro G _ _ f
  have h : ∀ x : G, (∑ y : G, f (x + y)) = ∑ z : G, f z := fun x =>
    Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
