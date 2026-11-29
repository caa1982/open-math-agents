import OMAStatements.S_oeis_a322108
import Mathlib

open OMA.S_oeis_a322108

lemma cum : ∀ j : ℕ, cumulative (2 * j) = j * (j + 1) ∧ cumulative (2 * j + 1) = (j + 1) ^ 2
  | 0 => by decide
  | j + 1 => by
    obtain ⟨_, h2⟩ := cum j
    have e1 : cumulative (2 * j + 2) = cumulative (2 * j + 1) + (2 * j + 1 + 2) / 2 := by
      unfold cumulative; rw [Finset.sum_range_succ]
    have e2 : cumulative (2 * j + 3) = cumulative (2 * j + 2) + (2 * j + 2 + 2) / 2 := by
      unfold cumulative; rw [Finset.sum_range_succ]
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, show 2 * j + 2 + 1 = 2 * j + 3 by ring, e2, e1, h2,
      show (2 * j + 1 + 2) / 2 = j + 1 by omega, show (2 * j + 2 + 2) / 2 = j + 2 by omega]
    constructor <;> ring

lemma ce (j : ℕ) : (cumulative (2 * j) : ℤ) = j * (j + 1) := by exact_mod_cast (cum j).1
lemma co (j : ℕ) : (cumulative (2 * j + 1) : ℤ) = (j + 1) ^ 2 := by exact_mod_cast (cum j).2

lemma st (n k : ℕ) (h : n * (n + 1) = 2 * k) : steps n = k := by
  unfold steps; rw [h]; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a322108.main := by
  intro n hn
  obtain ⟨q, rfl | rfl | rfl | rfl⟩ : ∃ q, n = 4 * q + 1 ∨ n = 4 * q + 2 ∨ n = 4 * q + 3 ∨
      n = 4 * q + 4 := ⟨(n - 1) / 4, by omega⟩
  · have h1 := st (4 * q + 1) (2 * (4 * q ^ 2 + 3 * q) + 1) (by ring)
    have h2 := st (4 * q) (2 * (4 * q ^ 2 + q)) (by ring)
    have hc : correction (4 * q + 1) = 2 := by
      unfold correction; split_ifs <;> omega
    unfold distance
    rw [show 4 * q + 1 - 1 = 4 * q by omega, h1, h2, hc, co, co]
    push_cast; ring
  · have h1 := st (4 * q + 2) (2 * (4 * q ^ 2 + 5 * q + 1) + 1) (by ring)
    have h2 := st (4 * q + 1) (2 * (4 * q ^ 2 + 3 * q) + 1) (by ring)
    have hc : correction (4 * q + 2) = 4 := by
      unfold correction; split_ifs <;> omega
    unfold distance
    rw [show 4 * q + 2 - 1 = 4 * q + 1 by omega, h1, h2, hc, co,
      show 2 * (4 * q ^ 2 + 3 * q) + 1 + 1 = 2 * (4 * q ^ 2 + 3 * q + 1) by ring, ce]
    push_cast; ring
  · have h1 := st (4 * q + 3) (2 * (4 * q ^ 2 + 7 * q + 3)) (by ring)
    have h2 := st (4 * q + 2) (2 * (4 * q ^ 2 + 5 * q + 1) + 1) (by ring)
    have hc : correction (4 * q + 3) = 2 := by
      unfold correction; split_ifs <;> omega
    unfold distance
    rw [show 4 * q + 3 - 1 = 4 * q + 2 by omega, h1, h2, hc, ce,
      show 2 * (4 * q ^ 2 + 5 * q + 1) + 1 + 1 = 2 * (4 * q ^ 2 + 5 * q + 2) by ring, ce]
    push_cast; ring
  · have h1 := st (4 * q + 4) (2 * (4 * q ^ 2 + 9 * q + 5)) (by ring)
    have h2 := st (4 * q + 3) (2 * (4 * q ^ 2 + 7 * q + 3)) (by ring)
    have hc : correction (4 * q + 4) = 0 := by
      unfold correction; split_ifs <;> omega
    unfold distance
    rw [show 4 * q + 4 - 1 = 4 * q + 3 by omega, h1, h2, hc, ce, co]
    push_cast; ring
