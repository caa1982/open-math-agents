import OMAStatements.S_mo_216251
import Mathlib

open OMA.S_mo_216251

theorem OMA.solution : type_of% @OMA.S_mo_216251.main := by
  have key : ∀ {m : ℕ} (t : AddTerm m) (x : Fin m → ℤ),
      t.eval x = t.constant + ∑ j, t.coeffs j * x j := by
    intro m t x
    induction t with
    | atom i => simp [AddTerm.eval, AddTerm.constant, AddTerm.coeffs]
    | integer z => simp [AddTerm.eval, AddTerm.constant, AddTerm.coeffs]
    | plus a b iha ihb =>
      simp only [AddTerm.eval, AddTerm.constant, AddTerm.coeffs, iha, ihb, add_mul,
        Finset.sum_add_distrib]
      ring
  intro n m s _ F G
  refine ⟨fun i => (F i).constant, fun i => (G i).constant, fun i => (F i).coeffs,
    fun i => (G i).coeffs, fun x => ?_, ?_⟩
  · simp only [key]
  · simp only [key]
