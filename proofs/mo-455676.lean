import OMAStatements.S_mo_455676
import Mathlib

open OMA.S_mo_455676

theorem OMA.solution : type_of% @OMA.S_mo_455676.main := by
  intro m n child count₁ count₂
  have key : count₁ + count₂ = m := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin m => child i = true)
    simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at h
    exact h
  exact ⟨key, fun hn => by omega⟩
