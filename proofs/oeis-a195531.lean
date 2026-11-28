import OMAStatements.S_oeis_a195531
import Mathlib

open OMA.S_oeis_a195531

theorem bE (k : ℕ) : b (2 * k) = evenHyp (evenConvergent k) := by
  have h1 : 2 * k % 2 = 0 := by omega
  have h2 : 2 * k / 2 = k := by omega
  simp only [b, h1, h2, if_true]

theorem bO (k : ℕ) : b (2 * k + 1) = oddHyp (evenConvergent k) := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp only [b, h1, h2, show (1 : ℕ) ≠ 0 by omega, if_false]

theorem eS (k : ℕ) : evenConvergent (k + 1) = stride (evenConvergent k) := rfl

theorem brec (m : ℕ) : b (m + 3) = 3 * b (m + 2) + 3 * b (m + 1) - b m := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, m = 2 * k ∨ m = 2 * k + 1 := ⟨m / 2, by omega⟩
  · rw [show 2 * k + 3 = 2 * (k + 1) + 1 by ring, show 2 * k + 2 = 2 * (k + 1) by ring,
      bO, bE, bO, bE, eS]
    obtain ⟨u, v⟩ := evenConvergent k
    simp only [oddHyp, evenHyp, stride]
    ring
  · rw [show 2 * k + 1 + 3 = 2 * (k + 2) by ring, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring,
      show 2 * k + 1 + 1 = 2 * (k + 1) by ring, bE, bO, bE, bO, eS, eS]
    obtain ⟨u, v⟩ := evenConvergent k
    simp only [oddHyp, evenHyp, stride]
    ring

theorem arec (n : ℕ) : a (n + 4) = 3 * a (n + 3) + 3 * a (n + 2) - a (n + 1) := by
  simp only [a, show n + 4 ≠ 0 by omega, show n + 3 ≠ 0 by omega, show n + 2 ≠ 0 by omega,
    show n + 1 ≠ 0 by omega, if_false, show n + 4 - 1 = n + 3 by omega,
    show n + 3 - 1 = n + 2 by omega, show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
  exact brec n

theorem small : a 0 = 0 ∧ a 1 = 5 ∧ a 2 = 17 ∧ a 3 = 65 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · have := bE 0; simp only [a, show (1 : ℕ) ≠ 0 by omega, if_false]
    rw [show 1 - 1 = 2 * 0 by rfl, this]; rfl
  · have := bO 0; simp only [a, show (2 : ℕ) ≠ 0 by omega, if_false]
    rw [show 2 - 1 = 2 * 0 + 1 by rfl, this]; rfl
  · have := bE 1; simp only [a, show (3 : ℕ) ≠ 0 by omega, if_false]
    rw [show 3 - 1 = 2 * 1 by rfl, this]; rfl

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a195531.main := by
  refine ⟨arec, ?_⟩
  have hq : ∀ F : PowerSeries ℤ, (1 - 3 * X - 3 * X ^ 2 + X ^ 3) * F =
      F - C (3 : ℤ) * (F * X ^ 1) - C (3 : ℤ) * (F * X ^ 2) + F * X ^ 3 := by
    intro F; simp only [map_ofNat]; ring
  have hr : (X * (5 + 2 * X - X ^ 2) : PowerSeries ℤ) =
      C (5 : ℤ) * X ^ 1 + C (2 : ℤ) * X ^ 2 - X ^ 3 := by
    simp only [map_ofNat]; ring
  rw [hq, hr]
  ext n
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_C_mul, coeff_mk, coeff_X_pow, coeff_C]
  obtain ⟨s0, s1, s2, s3⟩ := small
  by_cases hn : n < 4
  · interval_cases n <;> simp [s0, s1, s2, s3]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 - 3 = m + 1 by omega, show 1 ≤ m + 4 by omega, show 2 ≤ m + 4 by omega,
      show 3 ≤ m + 4 by omega, if_true, show m + 3 ≠ 0 by omega, show m + 2 ≠ 0 by omega,
      show m + 4 ≠ 3 by omega, if_false, arec m]
    ring
