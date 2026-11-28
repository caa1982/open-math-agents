import OMAStatements.S_oeis_a236327
import Mathlib

open OMA.S_oeis_a236327

theorem gen10 (c : ℕ → ℤ) (hc : ∀ k, c (k + 5) = c k) (s : ℤ) (k : ℕ) :
    start c s (k + 10) = start c s k := by
  induction k with
  | zero =>
    simp only [start]
    rw [show (9 : ℕ) = 4 + 5 by rfl, show (8 : ℕ) = 3 + 5 by rfl, show (7 : ℕ) = 2 + 5 by rfl,
      show (6 : ℕ) = 1 + 5 by rfl, show (5 : ℕ) = 0 + 5 by rfl, hc, hc, hc, hc, hc]
    ring
  | succ k ih =>
    show 2 * c (k + 10) - start c s (k + 10) = 2 * c k - start c s k
    rw [ih, show k + 10 = k + 5 + 5 by ring, hc, hc]

theorem ctr5 (p : Fin 5 → ℤ) (k : ℕ) : ctr p (k + 5) = ctr p k := by
  simp only [ctr, Nat.add_mod_right]

theorem rad10 (k : ℕ) : radius (k + 10) = radius k := by
  simp only [radius, gen10 _ (ctr5 place)]
  rw [show k + 10 = k + 5 + 5 by ring, ctr5, ctr5]

theorem radmod (k : ℕ) : radius k = radius (k % 10) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge k 10 with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 10 := ⟨k - 10, by omega⟩
      rw [rad10, ih j (by omega), Nat.add_mod_right]

theorem rv : radius 0 = 1 ∧ radius 1 = 0 ∧ radius 2 = 1 ∧ radius 3 = 0 ∧ radius 4 = 1 ∧
    radius 5 = 5 ∧ radius 6 = 6 ∧ radius 7 = 5 ∧ radius 8 = 6 ∧ radius 9 = 5 := by decide

theorem pred_eq : (fun k => radius k ≠ 0) = (fun k => k % 10 ≠ 1 ∧ k % 10 ≠ 3) := by
  funext k
  apply propext
  rw [radmod]
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := rv
  have : k % 10 < 10 := Nat.mod_lt _ (by norm_num)
  interval_cases h : k % 10 <;> simp [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9]

theorem cnt (n : ℕ) : Nat.count (fun k => k % 10 ≠ 1 ∧ k % 10 ≠ 3) n = n - ((n + 8) / 10 + (n + 6) / 10) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.count_succ, ih]
    split_ifs <;> omega

def G (r : ℕ) : ℕ := if r = 0 then 0 else if r = 1 then 2 else r + 2

theorem nzv (i : ℕ) : nz i = 10 * (i / 8) + G (i % 8) := by
  unfold nz
  rw [pred_eq]
  have h8 : i % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hp : (10 * (i / 8) + G (i % 8)) % 10 ≠ 1 ∧ (10 * (i / 8) + G (i % 8)) % 10 ≠ 3 := by
    simp only [G]; split_ifs <;> omega
  have hc : Nat.count (fun k => k % 10 ≠ 1 ∧ k % 10 ≠ 3) (10 * (i / 8) + G (i % 8)) = i := by
    rw [cnt]; simp only [G]; split_ifs <;> omega
  have := Nat.nth_count (p := fun k => k % 10 ≠ 1 ∧ k % 10 ≠ 3) hp
  rwa [hc] at this

def val (r : ℕ) : ℤ := if r = 0 then 1 else if r = 1 then 1 else if r = 2 then 1 else
  if r = 3 then 5 else if r = 4 then 6 else if r = 5 then 5 else if r = 6 then 6 else 5
def pre (r : ℕ) : ℤ := if r = 0 then 0 else if r = 1 then 1 else if r = 2 then 2 else
  if r = 3 then 3 else if r = 4 then 8 else if r = 5 then 14 else if r = 6 then 19 else 25

theorem Rv (i : ℕ) : radius (nz i) = val (i % 8) := by
  rw [nzv, radmod]
  have h8 : i % 8 < 8 := Nat.mod_lt _ (by norm_num)
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := rv
  interval_cases h : i % 8 <;> simp [G, val, r0, r2, r4, r5, r6, r7, r8, r9] <;> omega

theorem Ssum (m : ℕ) : ∑ i ∈ Finset.range m, radius (nz i) = 30 * (m / 8 : ℕ) + pre (m % 8) := by
  induction m with
  | zero => simp [pre]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Rv]
    have : m % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have e1 : (m + 1) / 8 = if m % 8 = 7 then m / 8 + 1 else m / 8 := by split_ifs <;> omega
    have e2 : (m + 1) % 8 = if m % 8 = 7 then 0 else m % 8 + 1 := by split_ifs <;> omega
    rw [e1, e2]
    interval_cases h : m % 8 <;> simp [val, pre] <;> ring

theorem a4 (n : ℕ) : a (n + 4) = a n + 30 := by
  simp only [a, Ssum]
  rw [show 2 * (n + 4) = 2 * n + 1 * 8 by ring, Nat.add_mul_mod_self_right,
    Nat.add_mul_div_right _ _ (by norm_num : 0 < 8)]
  push_cast; ring

theorem av : a 0 = 0 ∧ a 1 = 2 ∧ a 2 = 8 ∧ a 3 = 19 ∧ a 4 = 30 := by
  simp only [a, Ssum]
  norm_num [pre]

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a236327.main := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := av
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ s _
    refine ⟨10, by norm_num, fun k => ⟨gen10 _ (ctr5 _) s k, ?_, by omega⟩⟩
    rw [show k + 10 = k + 5 + 5 by ring, ctr5, ctr5]
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 4 = m + 1 by omega,
      show m + 5 - 5 = m by omega, a4 (m + 1), a4 m]
    ring
  · have hq : ∀ F : PowerSeries ℚ, F * ((X - 1) ^ 2 * (X + 1) * (X ^ 2 + 1)) =
        F - F * X ^ 1 - F * X ^ 4 + F * X ^ 5 := by
      intro F; ring
    have hr : (X * (11 * X ^ 3 + 11 * X ^ 2 + 6 * X + 2) : PowerSeries ℚ) =
        C (11 : ℚ) * X ^ 4 + C (11 : ℚ) * X ^ 3 + C (6 : ℚ) * X ^ 2 + C (2 : ℚ) * X ^ 1 := by
      simp only [map_ofNat]; ring
    have hf : ∀ j, (if j = 0 then (0 : ℚ) else (a j : ℚ)) = a j := by
      intro j; split_ifs with h
      · subst h; simp [v0]
      · rfl
    rw [hq, hr]
    ext n
    simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk, hf]
    by_cases hn : n < 5
    · interval_cases n <;> simp only [coeff_C, v0, v1, v2, v3, v4] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have r1 := a4 (m + 1)
      have r2 := a4 m
      rw [show m + 1 + 4 = m + 5 by ring] at r1
      have r1' : (a (m + 5) : ℚ) = a (m + 1) + 30 := by exact_mod_cast r1
      have r2' : (a (m + 4) : ℚ) = a m + 30 := by exact_mod_cast r2
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 4 = m + 1 by omega,
        show m + 5 - 5 = m by omega, show 1 ≤ m + 5 by omega, show 4 ≤ m + 5 by omega,
        show 5 ≤ m + 5 by omega, if_true, r1', r2', coeff_C]
      norm_num
      split_ifs <;> first | omega | ring
  · intro n _
    simp only [a, Ssum]
    have h4 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have e1 : 2 * n / 8 = n / 4 := by omega
    have e2 : 2 * n % 8 = 2 * (n % 4) := by omega
    rw [e1, e2]
    interval_cases h : n % 4
    · have : (n + 1) / 4 = n / 4 := by omega
      have : (n + 2) / 4 = n / 4 := by omega
      simp only [pre]; push_cast; omega
    · have : (n + 1) / 4 = n / 4 := by omega
      have : (n + 2) / 4 = n / 4 := by omega
      simp only [pre]; push_cast; omega
    · have : (n + 1) / 4 = n / 4 := by omega
      have : (n + 2) / 4 = n / 4 + 1 := by omega
      simp only [pre]; push_cast; omega
    · have : (n + 1) / 4 = n / 4 + 1 := by omega
      have : (n + 2) / 4 = n / 4 + 1 := by omega
      simp only [pre]; push_cast; omega
