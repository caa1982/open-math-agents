import OMAStatements.S_mo_271626
import Mathlib

open OMA.S_mo_271626

namespace OMA.S_mo_271626.Dis

/-- Odd coordinates of an explicit feasible point with x 3 = 0: every value is copied from an
earlier coordinate, so all coordinates are 0 or 1. -/
def y (n : ℕ) : Bool :=
  if h0 : n ≤ 3 then false
  else if n = 7 then true
  else if h3 : n % 8 = 3 then y ((n - 5) / 2)
  else if h7 : n % 8 = 7 then y ((n - 11) / 4)
  else if n = 5 then true
  else if h1 : n % 8 = 1 then y ((n - 3) / 2)
  else if h5 : n % 8 = 5 then y ((n - 9) / 4)
  else false
termination_by n
decreasing_by all_goals omega

def x (n : ℕ) : ℝ :=
  if n % 2 = 1 then (if y n then 1 else 0) else (if y (n - 1) then 0 else 1)

theorem y1 : y 1 = false := by rw [y]; simp
theorem y3 : y 3 = false := by rw [y]; simp
theorem y5 : y 5 = true := by rw [y]; simp
theorem y7 : y 7 = true := by rw [y]; simp

theorem yA (k : ℕ) : y (8 * k + 11) = y (4 * k + 3) := by
  rw [y]
  have h1 : ¬ 8 * k + 11 ≤ 3 := by omega
  have h2 : 8 * k + 11 ≠ 7 := by omega
  have h3 : (8 * k + 11) % 8 = 3 := by omega
  have h4 : (8 * k + 11 - 5) / 2 = 4 * k + 3 := by omega
  simp only [h1, h2, h3, h4, dite_false, if_false, dite_true]
  all_goals simp

theorem yB (k : ℕ) : y (8 * k + 15) = y (2 * k + 1) := by
  rw [y]
  have h1 : ¬ 8 * k + 15 ≤ 3 := by omega
  have h2 : 8 * k + 15 ≠ 7 := by omega
  have h3 : ¬ (8 * k + 15) % 8 = 3 := by omega
  have h3' : (8 * k + 15) % 8 = 7 := by omega
  have h4 : (8 * k + 15 - 11) / 4 = 2 * k + 1 := by omega
  simp only [h1, h2, h3, h3', h4, dite_false, if_false, dite_true]
  all_goals simp

theorem yC (k : ℕ) : y (4 * k + 5) = y (4 * k + 7) := by
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact y5.trans y7.symm
    · have e1 : 4 * (j + j) + 7 = 8 * (j - 1) + 15 := by omega
      rw [e1, yB]
      rw [y]
      have h1 : ¬ 4 * (j + j) + 5 ≤ 3 := by omega
      have h2 : 4 * (j + j) + 5 ≠ 7 := by omega
      have h3 : ¬ (4 * (j + j) + 5) % 8 = 3 := by omega
      have h3' : ¬ (4 * (j + j) + 5) % 8 = 7 := by omega
      have h5 : 4 * (j + j) + 5 ≠ 5 := by omega
      have h6 : ¬ (4 * (j + j) + 5) % 8 = 1 := by omega
      have h7 : (4 * (j + j) + 5) % 8 = 5 := by omega
      have h4 : (4 * (j + j) + 5 - 9) / 4 = 2 * (j - 1) + 1 := by omega
      simp only [h1, h2, h3, h3', h5, h6, h7, h4, dite_false, if_false, dite_true]
      all_goals simp
  · have e1 : 4 * (2 * j + 1) + 7 = 8 * j + 11 := by omega
    rw [e1, yA]
    rw [y]
    have h1 : ¬ 4 * (2 * j + 1) + 5 ≤ 3 := by omega
    have h2 : 4 * (2 * j + 1) + 5 ≠ 7 := by omega
    have h3 : ¬ (4 * (2 * j + 1) + 5) % 8 = 3 := by omega
    have h3' : ¬ (4 * (2 * j + 1) + 5) % 8 = 7 := by omega
    have h5 : 4 * (2 * j + 1) + 5 ≠ 5 := by omega
    have h6 : (4 * (2 * j + 1) + 5) % 8 = 1 := by omega
    have h4 : (4 * (2 * j + 1) + 5 - 3) / 2 = 4 * j + 3 := by omega
    simp only [h1, h2, h3, h3', h5, h6, h4, dite_false, if_false, dite_true]
    all_goals simp

theorem xo (n : ℕ) (h : n % 2 = 1) : x n = if y n then 1 else 0 := by
  simp [x, h]

theorem feas : Feasible x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    unfold x
    split_ifs <;> norm_num
  · intro k
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (2 * k + 2) % 2 = 0 := by omega
    have h3 : 2 * k + 2 - 1 = 2 * k + 1 := by omega
    simp only [x, h1, h2, h3, if_true]
    cases y (2 * k + 1) <;> norm_num
  · rw [xo 1 rfl, xo 3 rfl, y1, y3]
    norm_num
  · rw [xo 1 rfl, xo 3 rfl, xo 7 rfl]
    rw [y1, y3, y7]
    norm_num
  · intro k
    rw [xo _ (by omega), xo _ (by omega), xo _ (by omega), xo _ (by omega), yA, yC]
    ring
  · intro k
    rw [xo _ (by omega), xo _ (by omega), xo _ (by omega), xo _ (by omega), yB, yC]
    ring

end OMA.S_mo_271626.Dis

open OMA.S_mo_271626.Dis

/-- The asker hopes to show that no feasible point has x 3 < 1. That is false for the system as
formalized: the point built from y (each coordinate x (4k+5) copies x (4k+7), each x (8k+11)
copies x (4k+3), each x (8k+15) copies x (2k+1), with x 1 = x 3 = 0, x 5 = x 7 = 1, and even
coordinates 1 minus their odd partner) satisfies every equation and has x 3 = 0. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_271626.main) := by
  intro h
  have := h x feas
  rw [xo 3 rfl, y3] at this
  norm_num at this
