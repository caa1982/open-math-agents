import OMAStatements.S_oeis_a059799
import Mathlib

open OMA.S_oeis_a059799

theorem OMA.solution : type_of% @OMA.S_oeis_a059799.main :=
  ⟨{n | Nat.Prime n ∧ ∃ k : ℕ, k ^ 2 = n + reverseDecimal n}, fun _ => Iff.rfl,
    fun s hs => Set.ext fun n => hs n⟩
