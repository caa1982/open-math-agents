import OMAStatements.S_mo_375795
import Mathlib

open OMA.S_mo_375795

theorem OMA.solution : type_of% @OMA.S_mo_375795.main := by
  intro V M W
  have h1 : ∀ x y z : Bool, 2 ≤ x.toNat + y.toNat + z.toNat ↔
      ((x || y) = true ∧ (x || z) = true ∧ (y || z) = true) := by decide
  have h2 : ∀ x y z : Bool, x.toNat + y.toNat + z.toNat ≤ 1 ↔
      ((!x || !y) = true ∧ (!x || !z) = true ∧ (!y || !z) = true) := by decide
  have key : ∀ b, feasible M W b ↔ cnf M W b := by
    intro b
    unfold feasible cnf blackCount
    simp only [h1, h2]
  exact ⟨fun ⟨b, hb⟩ => ⟨b, (key b).1 hb⟩, fun ⟨b, hb⟩ => ⟨b, (key b).2 hb⟩⟩
