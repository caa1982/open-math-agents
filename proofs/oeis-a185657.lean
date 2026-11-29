import OMAStatements.S_oeis_a185657
import Mathlib

open OMA.S_oeis_a185657

theorem OMA.solution : type_of% @OMA.S_oeis_a185657.main := by
  intro n ⟨_, h, _⟩
  have h2 : (n ^ 2 + n + 41) % 43 = 0 := Nat.mod_eq_zero_of_dvd h
  have key : ∀ r : ℕ, r < 43 → (r ^ 2 + r + 41) % 43 = 0 → r = 1 ∨ r = 41 := by decide
  have hr : ((n % 43) ^ 2 + n % 43 + 41) % 43 = 0 := by
    rw [← h2]; simp [Nat.pow_mod, Nat.add_mod]
  exact key _ (Nat.mod_lt _ (by norm_num)) hr
