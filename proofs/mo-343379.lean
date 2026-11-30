import OMAStatements.S_mo_343379
import Mathlib

open OMA.S_mo_343379

theorem OMA.solution : type_of% @OMA.S_mo_343379.main := by
  intro n f
  rw [← Finite.injective_iff_bijective]
  constructor
  · intro h a b hab
    have hc := h (f b)
    by_contra hne
    have : ({a, b} : Finset (Fin n)) ⊆ (Finset.univ.filter (fun x => f x = f b)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [hab]
    have := Finset.card_le_card this
    rw [Finset.card_pair hne] at this
    omega
  · intro h y
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact h (ha.trans hb.symm)
