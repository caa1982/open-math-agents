import OMAStatements.S_mo_268138
import Mathlib

open OMA.S_mo_268138

theorem OMA.solution : type_of% @OMA.S_mo_268138.main := by
  intro a h0 hs
  have key : ∀ n, a n = (Nat.centralBinom n : ℚ) := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [hs, ih]
      have e' : ((n : ℚ) + 1) * (Nat.centralBinom (n + 1) : ℚ)
          = 2 * (2 * n + 1) * Nat.centralBinom n := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ n
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
      linarith [e']
  exact ⟨key, fun n => ⟨Nat.centralBinom n, by rw [key]; norm_cast⟩⟩
