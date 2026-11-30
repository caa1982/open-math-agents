import OMAStatements.S_mo_283336
import Mathlib

open OMA.S_mo_283336

theorem OMA.solution : type_of% @OMA.S_mo_283336.main := by
  intro A _ r s hrs hs
  have hlt : ∀ i, Fintype.card (A (i + 1)) < Fintype.card (A i) := fun i =>
    Fintype.card_lt_of_injective_not_surjective (s i)
      (Function.LeftInverse.injective (hrs i)) (hs i)
  have key : ∀ i, Fintype.card (A i) + i ≤ Fintype.card (A 0) := by
    intro i
    induction i with
    | zero => simp
    | succ k ih => have := hlt k; omega
  have := key (Fintype.card (A 0) + 1)
  omega
