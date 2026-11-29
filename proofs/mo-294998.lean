import OMAStatements.S_mo_294998
import Mathlib

open OMA.S_mo_294998

theorem OMA.solution : type_of% @OMA.S_mo_294998.main := by
  have h : ∀ n ≤ 40, 1 ≤ n → ∑ a ∈ n.divisors, ((n / a).divisors.card) =
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m => 0 < m ∧ m ^ 2 ∣ n),
        (((n / m ^ 2) ^ 2).divisors.card) := by decide +kernel
  intro n h1 h2
  exact h n h2 h1
