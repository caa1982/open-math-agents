import OMAStatements.S_mo_154699
import Mathlib

open OMA.S_mo_154699

theorem OMA.solution : type_of% @OMA.S_mo_154699.main := by
  intro X Y f
  refine ⟨fun F G => ⟨⟨?_⟩, ⟨?_⟩⟩, fun F => ⟨?_, ?_⟩, fun _ U V => ⟨?_, fun ho => ⟨ho _ U.2,
    Set.image_subset_iff⟩⟩⟩
  · exact
      { toFun := fun φ x a => φ (f x) ⟨⟨x, rfl⟩, a⟩
        invFun := fun ψ y p => p.1.2 ▸ ψ p.1.1 p.2
        left_inv := by
          intro φ; funext y p
          obtain ⟨⟨x, rfl⟩, a⟩ := p
          rfl
        right_inv := by intro ψ; rfl }
  · exact
      { toFun := fun φ y g p => φ p.1 (p.2.symm ▸ g)
        invFun := fun ψ x g => ψ (f x) g ⟨x, rfl⟩
        left_inv := by intro φ; rfl
        right_inv := by
          intro ψ; funext y g p
          obtain ⟨x, rfl⟩ := p
          rfl }
  · ext y
    constructor
    · rintro ⟨⟨⟨x, hx⟩, a⟩⟩
      exact ⟨x, ⟨a⟩, hx⟩
    · rintro ⟨x, ⟨a⟩, rfl⟩
      exact ⟨⟨⟨x, rfl⟩, a⟩⟩
  · ext y
    constructor
    · rintro ⟨φ⟩ x hx
      exact ⟨φ ⟨x, hx⟩⟩
    · intro h
      exact ⟨fun p => (h p.1 p.2).some⟩
  · constructor
    · intro h
      apply interior_maximal _ V.2
      intro y hy x hx
      apply h
      show f x ∈ (V : Set Y)
      rw [hx]; exact hy
    · intro h x hx
      exact interior_subset (h hx) x rfl
