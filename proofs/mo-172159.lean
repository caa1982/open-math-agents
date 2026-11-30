import OMAStatements.S_mo_172159
import Mathlib

open OMA.S_mo_172159

theorem OMA.solution : type_of% @OMA.S_mo_172159.main := by
  intro n E a b h hb
  obtain ⟨i, hi⟩ : ∃ i, i ∉ E := by
    by_contra hc
    push_neg at hc
    have : E = Finset.univ := Finset.eq_univ_of_forall hc
    rw [this, Finset.card_univ, Fintype.card_fin] at h
    omega
  exact ⟨i, hi, hb i hi⟩
