import OMAStatements.S_mo_299088
import Mathlib

open OMA.S_mo_299088
open scoped commutatorElement

theorem OMA.solution : type_of% @OMA.S_mo_299088.main := by
  intro G _
  constructor
  · intro h a b c d
    classical
    let H := Subgroup.closure (({a, b, c, d} : Finset G) : Set G)
    have hH := h H ⟨{a, b, c, d}, by
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      simp, rfl⟩
    have mem : ∀ x ∈ ({a, b, c, d} : Finset G), x ∈ H := fun x hx =>
      Subgroup.subset_closure (by simpa using hx)
    have := hH ⟨a, mem a (by simp)⟩ ⟨b, mem b (by simp)⟩ ⟨c, mem c (by simp)⟩
      ⟨d, mem d (by simp)⟩
    have := congrArg (fun x : H => (x : G)) this
    simpa [commutatorElement_def] using this
  · intro h H _ a b c d
    apply Subtype.ext
    have := h a b c d
    simpa [commutatorElement_def] using this
