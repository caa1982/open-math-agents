import OMAStatements.S_oeis_a072768
import Mathlib

open OMA.S_oeis_a072768

theorem idx_le (n : ℕ) : A025581 n ≤ n ∧ A002262 n ≤ n := by
  have h1 : Nat.sqrt (8 * n + 1) ≤ 2 * n + 1 := by
    calc Nat.sqrt (8 * n + 1) ≤ Nat.sqrt ((2 * n + 1) * (2 * n + 1)) :=
          Nat.sqrt_le_sqrt (by nlinarith [Nat.le_mul_self n])
      _ = 2 * n + 1 := Nat.sqrt_eq (2 * n + 1)
  simp only [A025581, A002262, triRow]
  omega

theorem fix : rastxx A071673 = A071673 := by
  funext n
  cases n with
  | zero => simp [rastxx, A071673]
  | succ n => simp only [rastxx]; rw [A071673]

theorem stab : ∀ n : ℕ, ∀ g : ℕ → ℕ, ∀ m : ℕ, n < m → (rastxx^[m] g) n = A071673 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Function.iterate_succ_apply']
    cases n with
    | zero => simp [rastxx, A071673]
    | succ n =>
      simp only [rastxx]
      rw [A071673]
      have hi := idx_le n
      rw [ih (A025581 n) (by omega) g k (by omega), ih (A002262 n) (by omega) g k (by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a072768.main :=
  ⟨fix, fun n => ⟨n + 1, fun m hm => stab n A072643 m (by omega)⟩⟩
