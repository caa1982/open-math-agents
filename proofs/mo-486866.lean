import OMAStatements.S_mo_486866
import Mathlib

open OMA.S_mo_486866

def S8e : Bool × Bool ≃ Bool × Bool where
  toFun p := (xor p.1 p.2, p.2)
  invFun p := (xor p.1 p.2, p.2)
  left_inv := by intro p; rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl
  right_inv := by intro p; rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_486866.main := by
  refine ⟨id, not, ⟨S8e, ?_⟩, ?_⟩
  · intro p; rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl
  · rintro ⟨e, he⟩
    have := he true
    cases h : e true <;> simp [h] at this
