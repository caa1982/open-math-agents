import OMAStatements.S_oeis_a103990
import Mathlib

open OMA.S_oeis_a103990

theorem bd_big (i j : ℕ) (hi : 2 ≤ i) : boundary i j = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  rcases j with _ | _ | j <;> rfl

theorem bd0 (j : ℕ) : boundary 0 (j + 2) = 0 := rfl
theorem bd1 (j : ℕ) : boundary 1 (j + 1) = 0 := rfl

theorem reg_big (i j : ℕ) (hi : 2 ≤ i) : regular i j = 0 := by
  induction j with
  | zero => simp [regular, bd_big i 0 hi]
  | succ j ih =>
    have : ¬ (i = 0 ∧ j = 0) := by omega
    simp [regular, this, ih, bd_big i (j + 1) hi]

theorem reg1 (j : ℕ) : regular 1 j = -2 / ((j : ℚ) + 1) := by
  induction j with
  | zero => norm_num [regular, boundary]
  | succ j ih =>
    simp only [regular, bd1, ih]
    simp
    field_simp
    ring

theorem reg_succ (i j : ℕ) : regular i (j + 1) = if i = 0 ∧ j = 0 then 1
    else (((j + 1 : ℕ) : ℚ) * regular i j + boundary i (j + 1)) / (2 * (i : ℚ) + j) := by
  rw [regular]

theorem reg0 (j : ℕ) : regular 0 (j + 1) = (j : ℚ) + 1 := by
  induction j with
  | zero => simp [regular]
  | succ j ih =>
    rw [reg_succ, if_neg (by omega), ih, bd0]
    push_cast
    field_simp
    ring

theorem low0 (m : ℕ) : lower 0 (m + 1) = -2 + ((m : ℚ) + 1) - ((m : ℚ) + 1) ^ 2 := by
  simp only [lower, zero_add, Nat.add_sub_cancel, reg1, reg0]
  push_cast
  field_simp
  ring

theorem low1 (m : ℕ) : lower 1 m = -2 * (-2 / ((m : ℚ) + 2) + ((m : ℚ) + 3) - 2 * ((m : ℚ) + 2)) +
    (m : ℚ) * (-2 / ((m : ℚ) + 2) + 4 / ((m : ℚ) + 1)) := by
  simp only [lower]
  rw [show 1 - 1 = 0 by rfl, reg_big 2 _ le_rfl, reg1, reg1, show m + 3 = (m + 2) + 1 by omega,
    reg0, show m + 2 = (m + 1) + 1 by omega, reg0]
  push_cast
  field_simp
  ring

theorem low2 (m : ℕ) : lower 2 m = -4 * (-2 / ((m : ℚ) + 4) + 4 / ((m : ℚ) + 3)) := by
  simp only [lower]
  rw [show 2 - 1 = 1 by rfl, reg_big 2 _ le_rfl, reg_big 2 _ le_rfl, reg_big 3 _ (by norm_num),
    reg1, reg1]
  push_cast
  field_simp
  ring

theorem low_big (i m : ℕ) (hi : 3 ≤ i) : lower i m = 0 := by
  have hA : ∀ j, regular i j = 0 := fun j => reg_big i j (by omega)
  have hB : ∀ j, regular (i - 1) j = 0 := fun j => reg_big (i - 1) j (by omega)
  have hC : ∀ j, regular (i + 1) j = 0 := fun j => reg_big (i + 1) j (by omega)
  simp only [lower, hA, hB, hC]
  ring

theorem pole_big (i j : ℕ) (hi : 3 ≤ i) : pole i j = 0 := by
  induction j with
  | zero => simp [pole, low_big i 0 hi]
  | succ j ih => simp [pole, ih, low_big i (j + 1) hi]

theorem pole0 (j : ℕ) : pole 0 j = -((j : ℚ) ^ 3 + 5 * j) / (3 * ((j : ℚ) + 1)) := by
  induction j with
  | zero => simp [pole, lower]
  | succ j ih =>
    simp only [pole, ih, low0]
    push_cast
    field_simp
    ring

theorem pole1 (j : ℕ) : pole 1 j =
    (3 * (j : ℚ) ^ 3 + 23 * j ^ 2 + 70 * j + 48) / (6 * ((j : ℚ) + 2) * ((j : ℚ) + 3)) := by
  induction j with
  | zero => simp only [pole, low1]; norm_num
  | succ j ih =>
    simp only [pole, ih, low1]
    push_cast
    field_simp
    ring

theorem pole2 (j : ℕ) : pole 2 j = -(6 * (j : ℚ) + 40) / (3 * ((j : ℚ) + 4) * ((j : ℚ) + 5)) := by
  induction j with
  | zero => simp only [pole, low2]; norm_num
  | succ j ih =>
    simp only [pole, ih, low2]
    push_cast
    field_simp
    ring

theorem sum3 (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * pole i (2 * (n - i)) =
      ∑ i ∈ Finset.range 3, (n.choose i : ℚ) * pole i (2 * (n - i)) := by
  have key : ∀ N, ∑ i ∈ Finset.range (N + 3), (n.choose i : ℚ) * pole i (2 * (n - i)) =
      ∑ i ∈ Finset.range 3, (n.choose i : ℚ) * pole i (2 * (n - i)) := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [show N + 1 + 3 = (N + 3) + 1 by omega, Finset.sum_range_succ, ih,
        pole_big (N + 3) _ (by omega)]
      ring
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    rw [Finset.sum_range_succ (n := 2)]
    simp
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
    rw [show N + 2 + 1 = N + 3 by omega, key]

theorem OMA.solution : type_of% @OMA.S_oeis_a103990.main := by
  intro n hn
  unfold endpoint
  rw [sum3 n hn]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pole0, pole1, pole2]
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [show m + 2 - 0 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega,
      show m + 2 - 2 = m by omega, Nat.cast_choose_two, Nat.choose_zero_right,
      Nat.choose_one_right]
    push_cast
    field_simp
    ring
