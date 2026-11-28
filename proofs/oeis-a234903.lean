import OMAStatements.S_oeis_a234903
import Mathlib

open OMA.S_oeis_a234903

theorem ctr3 (k : ℕ) : ctr place (k + 3) = ctr place k := by
  simp only [ctr, Nat.add_mod_right]

theorem st6 (k : ℕ) : start (ctr place) 2 (k + 6) = start (ctr place) 2 k := by
  induction k with
  | zero => decide
  | succ k ih =>
    show 2 * ctr place (k + 6) - start (ctr place) 2 (k + 6) = 2 * ctr place k - start (ctr place) 2 k
    rw [ih, ctr3 (k + 3), ctr3 k]

theorem rad6 (k : ℕ) : radius (k + 6) = radius k := by
  simp only [radius, st6, ctr3 (k + 3), ctr3 k]

theorem radmod (k : ℕ) : radius k = radius (k % 6) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge k 6 with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
      rw [rad6, ih j (by omega), Nat.add_mod_right]

theorem rv : radius 0 = 1 ∧ radius 1 = 3 ∧ radius 2 = 4 ∧ radius 3 = 3 ∧ radius 4 = 1 ∧
    radius 5 = 0 := by decide

theorem pred_eq : (fun k => radius k ≠ 0) = (fun k => k % 6 ≠ 5) := by
  funext k
  apply propext
  rw [radmod]
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := rv
  have : k % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases h : k % 6 <;> simp [r0, r1, r2, r3, r4, r5]

theorem cnt (n : ℕ) : Nat.count (fun k => k % 6 ≠ 5) n = n - n / 6 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.count_succ, ih]
    split_ifs <;> omega

theorem nzv (i : ℕ) : nz i = 6 * (i / 5) + i % 5 := by
  unfold nz
  rw [pred_eq]
  have hp : (6 * (i / 5) + i % 5) % 6 ≠ 5 := by omega
  have hc : Nat.count (fun k => k % 6 ≠ 5) (6 * (i / 5) + i % 5) = i := by
    rw [cnt]; omega
  have := Nat.nth_count (p := fun k => k % 6 ≠ 5) hp
  rwa [hc] at this

def val (r : ℕ) : ℤ := if r = 0 then 1 else if r = 1 then 3 else if r = 2 then 4 else if r = 3 then 3 else 1
def pre (r : ℕ) : ℤ := if r = 0 then 0 else if r = 1 then 1 else if r = 2 then 4 else if r = 3 then 8 else 11

theorem Rv (i : ℕ) : radius (nz i) = val (i % 5) := by
  rw [nzv, radmod]
  have e : (6 * (i / 5) + i % 5) % 6 = i % 5 := by omega
  rw [e]
  obtain ⟨r0, r1, r2, r3, r4, -⟩ := rv
  have : i % 5 < 5 := Nat.mod_lt _ (by norm_num)
  interval_cases h : i % 5 <;> simp [val, r0, r1, r2, r3, r4]

theorem Ssum (m : ℕ) : ∑ i ∈ Finset.range m, radius (nz i) = 12 * (m / 5 : ℕ) + pre (m % 5) := by
  induction m with
  | zero => simp [pre]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Rv]
    have : m % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have e1 : (m + 1) / 5 = if m % 5 = 4 then m / 5 + 1 else m / 5 := by split_ifs <;> omega
    have e2 : (m + 1) % 5 = if m % 5 = 4 then 0 else m % 5 + 1 := by split_ifs <;> omega
    rw [e1, e2]
    interval_cases h : m % 5 <;> simp [val, pre] <;> ring

theorem a5 (n : ℕ) : a (n + 5) = a n + 24 := by
  simp only [a, Ssum]
  rw [show 2 * (n + 5) = 2 * n + 2 * 5 by ring, Nat.add_mul_mod_self_right,
    Nat.add_mul_div_right _ _ (by norm_num : 0 < 5)]
  push_cast; ring

theorem av : a 0 = 0 ∧ a 1 = 4 ∧ a 2 = 11 ∧ a 3 = 13 ∧ a 4 = 20 ∧ a 5 = 24 := by
  simp only [a, Ssum]
  norm_num [pre]

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a234903.main := by
  have hq : ∀ F : PowerSeries ℚ, F * ((1 - X) * (1 - X ^ 5)) =
      F - F * X ^ 1 - F * X ^ 5 + F * X ^ 6 := by
    intro F; ring
  have hr : (X * (4 * X ^ 4 + 7 * X ^ 3 + 2 * X ^ 2 + 7 * X + 4) : PowerSeries ℚ) =
      C (4 : ℚ) * X ^ 5 + C (7 : ℚ) * X ^ 4 + C (2 : ℚ) * X ^ 3 + C (7 : ℚ) * X ^ 2 +
        C (4 : ℚ) * X ^ 1 := by
    simp only [map_ofNat]; ring
  rw [hq, hr]
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := av
  have hf : ∀ j, (if j = 0 then (0 : ℚ) else (a j : ℚ)) = a j := by
    intro j; split_ifs with h
    · subst h; simp [v0]
    · rfl
  ext n
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk, hf]
  by_cases hn : n < 6
  · interval_cases n <;> simp only [coeff_C, v0, v1, v2, v3, v4, v5] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have r1 := a5 (m + 1)
    have r2 := a5 m
    rw [show m + 1 + 5 = m + 6 by ring] at r1
    have r1' : (a (m + 6) : ℚ) = a (m + 1) + 24 := by exact_mod_cast r1
    have r2' : (a (m + 5) : ℚ) = a m + 24 := by exact_mod_cast r2
    simp only [show m + 6 - 1 = m + 5 by omega, show m + 6 - 5 = m + 1 by omega,
      show m + 6 - 6 = m by omega, show 1 ≤ m + 6 by omega, show 5 ≤ m + 6 by omega,
      show 6 ≤ m + 6 by omega, if_true, r1', r2', coeff_C]
    norm_num
    split_ifs <;> first | omega | ring
