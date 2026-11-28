import OMAStatements.S_oeis_a160481
import Mathlib

open OMA.S_oeis_a160481

theorem diag (N : ℕ) : beta N N = 0 := by
  cases N with
  | zero => rfl
  | succ n => simp [beta]

theorem b1 (n : ℕ) : beta (n + 2) 1 = (2 * ((n + 1 : ℕ) : ℤ) - 1) ^ 2 * beta (n + 1) 1 -
    ((2 * (n + 1) - 2).factorial : ℤ) := by
  rw [beta]; simp

theorem bk (n k : ℕ) (hk : k < n) : beta (n + 2) (k + 2) =
    (2 * ((n + 1 : ℕ) : ℤ) - 1) ^ 2 * beta (n + 1) (k + 2) - beta (n + 1) (k + 1) := by
  rw [beta]
  have h1 : ¬ (n + 1 ≤ k + 1) := by omega
  simp [h1]

theorem aR (N : ℕ) : a N = ∑ k ∈ Finset.range (N - 1), beta N (k + 1) := by
  unfold a
  generalize N - 1 = M
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem rec (n : ℕ) : a (n + 2) = ((2 * ((n + 1 : ℕ) : ℤ) - 1) ^ 2 - 1) * a (n + 1) -
    ((2 * (n + 1) - 2).factorial : ℤ) := by
  rw [aR, aR, show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
  have hA : ∑ k ∈ Finset.range n, beta (n + 1) (k + 1) =
      beta (n + 1) 1 + ∑ k ∈ Finset.range n, beta (n + 1) (k + 2) - beta (n + 1) (n + 1) := by
    have e1 := Finset.sum_range_succ (fun k => beta (n + 1) (k + 1)) n
    have e2 := Finset.sum_range_succ' (fun k => beta (n + 1) (k + 1)) n
    linarith
  rw [diag, sub_zero] at hA
  rw [Finset.sum_range_succ', b1]
  have hB : ∑ k ∈ Finset.range n, beta (n + 2) (k + 1 + 1) =
      ∑ k ∈ Finset.range n, ((2 * ((n + 1 : ℕ) : ℤ) - 1) ^ 2 * beta (n + 1) (k + 2) -
        beta (n + 1) (k + 1)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    exact bk n k hk
  rw [hB, Finset.sum_sub_distrib, ← Finset.mul_sum, hA]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a160481.main := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  rw [show 2 * (j + 2) - 3 = 2 * j + 1 by omega, show j + 2 - 1 = j + 1 by omega,
    show j + 2 - 2 = j by omega]
  induction j with
  | zero =>
    rw [aR]
    simp [beta]
  | succ j ih =>
    rw [show j + 1 + 2 = j + 1 + 1 + 1 by ring] at *
    rw [rec, show j + 1 + 1 = j + 2 by ring, ih (by omega), show 2 * (j + 2) - 2 = 2 * j + 2 by omega,
      show 2 * (j + 1) + 1 = 2 * j + 3 by ring]
    have f1 : (2 * j + 3).factorial = (2 * j + 3) * ((2 * j + 2) * (2 * j + 1).factorial) := by
      rw [show 2 * j + 3 = 2 * j + 1 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    have f2 : (2 * j + 2).factorial = (2 * j + 2) * (2 * j + 1).factorial := by
      rw [show 2 * j + 2 = 2 * j + 1 + 1 by ring, Nat.factorial_succ]
    have f3 : (j + 2).factorial = (j + 2) * ((j + 1) * j.factorial) := by
      rw [show j + 2 = j + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    have f4 : (j + 1).factorial = (j + 1) * j.factorial := Nat.factorial_succ j
    rw [f1, f2, f3, f4]
    push_cast
    ring
