import OMAStatements.S_mo_442862
import Mathlib

open OMA.S_mo_442862

theorem OMA.solution : type_of% @OMA.S_mo_442862.main := by
  intro E _ _ Y V hY hV h0
  have hV' : ∀ t, V t = 0 := fun t => by
    rw [is_const_of_deriv_eq_zero (fun s => (hV s).differentiableAt) (fun s => (hV s).deriv) t 0]
    exact h0 0 le_rfl
  exact ⟨hV', fun s t => is_const_of_deriv_eq_zero (fun u => (hY u).differentiableAt)
    (fun u => by rw [(hY u).deriv, hV']) s t⟩
