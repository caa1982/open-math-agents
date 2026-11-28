import OMAStatements.S_oeis_a245691
import Mathlib

open OMA.S_oeis_a245691

/-- Invariant: after i steps the trajectory of 3n is 3 times the Collatz iterate, or half of it
when the Collatz iterate is 1 mod 3. -/
theorem a245691_inv (n : ℕ) (i : ℕ) :
    step^[i] (3 * n) = 3 * collatz^[i] n ∨
      (2 * step^[i] (3 * n) = collatz^[i] n ∧ collatz^[i] n % 3 = 1) := by
  induction i with
  | zero => left; simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    generalize step^[i] (3 * n) = s at ih ⊢
    generalize collatz^[i] n = c at ih ⊢
    unfold step collatz
    rcases ih with h | ⟨h1, h2⟩ <;> split_ifs <;> omega

theorem a245691_six (n i : ℕ) : step^[i] (3 * n) = 6 ↔ collatz^[i] n = 2 := by
  rcases a245691_inv n i with h | ⟨h1, h2⟩ <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a245691.main := by
  intro n hn k
  have key : {j : ℕ | 1 ≤ j ∧ T n j = 6} = {j : ℕ | collatz^[j] n = 1} := by
    ext j
    simp only [Set.mem_setOf_eq]
    rcases j with _ | i
    · simp only [Function.iterate_zero, id]
      constructor
      · intro h; omega
      · intro h; omega
    · simp only [T, Function.iterate_succ_apply']
      rw [a245691_six]
      constructor
      · rintro ⟨-, h⟩
        rw [h]
        decide
      · intro h
        refine ⟨by omega, ?_⟩
        generalize collatz^[i] n = c at h
        unfold collatz at h
        split_ifs at h <;> omega
  rw [key]
