import OMAStatements.S_oeis_a266616
import Mathlib

open OMA.S_oeis_a266616 PowerSeries

lemma a266616_step (t : ℕ) (i : ℤ) :
    state (t + 1) i = eca 41 (state t (i - 1)) (state t i) (state t (i + 1)) := rfl

lemma a266616_all (k : ℕ) :
    (∀ i : ℤ, state (4 * k) i = if i = 4 * (k : ℤ) then true else false) ∧
    (∀ i : ℤ, state (4 * k + 1) i =
      if i = 4 * (k : ℤ) - 1 ∨ i = 4 * (k : ℤ) ∨ i = 4 * (k : ℤ) + 1 then false else true) ∧
    (∀ i : ℤ, state (4 * k + 2) i = if i = 4 * (k : ℤ) ∨ i = 4 * (k : ℤ) + 2 then true else false) ∧
    (∀ i : ℤ, state (4 * k + 3) i = if i = 4 * (k : ℤ) - 1 ∨ i = 4 * (k : ℤ) ∨
      i = 4 * (k : ℤ) + 2 ∨ i = 4 * (k : ℤ) + 3 then false else true) := by
  have chain : ∀ k : ℕ, (∀ i : ℤ, state (4 * k) i = if i = 4 * (k : ℤ) then true else false) →
      (∀ i : ℤ, state (4 * k) i = if i = 4 * (k : ℤ) then true else false) ∧
      (∀ i : ℤ, state (4 * k + 1) i =
        if i = 4 * (k : ℤ) - 1 ∨ i = 4 * (k : ℤ) ∨ i = 4 * (k : ℤ) + 1 then false else true) ∧
      (∀ i : ℤ, state (4 * k + 2) i = if i = 4 * (k : ℤ) ∨ i = 4 * (k : ℤ) + 2 then true else false) ∧
      (∀ i : ℤ, state (4 * k + 3) i = if i = 4 * (k : ℤ) - 1 ∨ i = 4 * (k : ℤ) ∨
        i = 4 * (k : ℤ) + 2 ∨ i = 4 * (k : ℤ) + 3 then false else true) := by
    intro k h0
    have h1 : ∀ i : ℤ, state (4 * k + 1) i =
        if i = 4 * (k : ℤ) - 1 ∨ i = 4 * (k : ℤ) ∨ i = 4 * (k : ℤ) + 1 then false else true := by
      intro i; rw [a266616_step, h0, h0, h0]; split_ifs <;> first | decide | omega
    have h2 : ∀ i : ℤ, state (4 * k + 2) i =
        if i = 4 * (k : ℤ) ∨ i = 4 * (k : ℤ) + 2 then true else false := by
      intro i; rw [a266616_step, h1, h1, h1]; split_ifs <;> first | decide | omega
    have h3 : ∀ i : ℤ, state (4 * k + 3) i = if i = 4 * (k : ℤ) - 1 ∨ i = 4 * (k : ℤ) ∨
        i = 4 * (k : ℤ) + 2 ∨ i = 4 * (k : ℤ) + 3 then false else true := by
      intro i; rw [a266616_step, h2, h2, h2]; split_ifs <;> first | decide | omega
    exact ⟨h0, h1, h2, h3⟩
  induction k with
  | zero =>
    apply chain
    intro i
    simp only [state, Nat.cast_zero, mul_zero]
    by_cases h : i = 0 <;> simp [h]
  | succ k ih =>
    apply chain
    intro i
    rw [show 4 * (k + 1) = (4 * k + 3) + 1 by omega, a266616_step, ih.2.2.2, ih.2.2.2, ih.2.2.2]
    push_cast
    split_ifs <;> first | decide | omega

lemma a266616_c0 (k : ℕ) : cells (4 * k) = 8 * k := by
  unfold cells
  have : (Finset.range (2 * (4 * k) + 1)).filter
      (fun i : ℕ => !state (4 * k) ((i : ℤ) - ((4 * k : ℕ) : ℤ))) = Finset.range (8 * k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, (a266616_all k).1]
    split_ifs with h <;> simp <;> push_cast at h ⊢ <;> omega
  rw [this, Finset.card_range]

lemma a266616_c1 (k : ℕ) : cells (4 * k + 1) = 3 := by
  unfold cells
  have : (Finset.range (2 * (4 * k + 1) + 1)).filter
      (fun i : ℕ => !state (4 * k + 1) ((i : ℤ) - ((4 * k + 1 : ℕ) : ℤ))) =
      Finset.Icc (8 * k) (8 * k + 2) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, (a266616_all k).2.1]
    split_ifs with h <;> simp <;> push_cast at h ⊢ <;> omega
  rw [this, Nat.card_Icc]
  omega

lemma a266616_c2 (k : ℕ) : cells (4 * k + 2) = 8 * k + 3 := by
  unfold cells
  have : (Finset.range (2 * (4 * k + 2) + 1)).filter
      (fun i : ℕ => !state (4 * k + 2) ((i : ℤ) - ((4 * k + 2 : ℕ) : ℤ))) =
      Finset.range (8 * k + 2) ∪ Finset.Icc (8 * k + 3) (8 * k + 3) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Icc,
      (a266616_all k).2.2.1]
    split_ifs with h <;> simp <;> push_cast at h ⊢ <;> omega
  rw [this, Finset.card_union_of_disjoint]
  · simp only [Finset.card_range, Nat.card_Icc]
    omega
  · rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2
    omega

lemma a266616_c3 (k : ℕ) : cells (4 * k + 3) = 4 := by
  unfold cells
  have : (Finset.range (2 * (4 * k + 3) + 1)).filter
      (fun i : ℕ => !state (4 * k + 3) ((i : ℤ) - ((4 * k + 3 : ℕ) : ℤ))) =
      Finset.Icc (8 * k + 2) (8 * k + 3) ∪ Finset.Icc (8 * k + 5) (8 * k + 6) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Icc,
      (a266616_all k).2.2.2]
    split_ifs with h <;> simp <;> push_cast at h ⊢ <;> omega
  rw [this, Finset.card_union_of_disjoint]
  · simp only [Nat.card_Icc]
    omega
  · rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega

lemma a266616_closed (n : ℕ) : (a n : ℤ) =
    if n % 4 = 0 then 2 * (n : ℤ) else if n % 4 = 1 then 3 else if n % 4 = 2 then 2 * (n : ℤ) - 1
    else 4 := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r := ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num),
    (Nat.div_add_mod n 4).symm⟩
  unfold a
  interval_cases r
  · rw [add_zero, a266616_c0]; simp; ring
  · rw [a266616_c1, if_neg (by omega), if_pos (by omega)]; norm_num
  · rw [a266616_c2, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; push_cast; ring
  · rw [a266616_c3, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num

lemma a266616_rec (n : ℕ) (h : 6 ≤ n) : (a n : ℤ) = a (n - 2) + a (n - 4) - a (n - 6) := by
  rw [a266616_closed n, a266616_closed (n - 2), a266616_closed (n - 4), a266616_closed (n - 6)]
  have e1 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have e2 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
  have e3 : ((n - 6 : ℕ) : ℤ) = (n : ℤ) - 6 := by omega
  rw [e1, e2, e3]
  split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a266616.main := by
  refine ⟨fun n hn => a266616_rec n (by omega), ?_⟩
  have hq : ∀ F : PowerSeries ℤ, F * ((1 - X) ^ 2 * (1 + X) ^ 2 * (1 + X ^ 2)) =
      F - F * X ^ 2 - F * X ^ 4 + F * X ^ 6 := by
    intro F; ring
  have hr : (X * (3 + 3 * X + X ^ 2 + 5 * X ^ 3 - 4 * X ^ 4) : PowerSeries ℤ) =
      X ^ 1 * C (3 : ℤ) + X ^ 2 * C (3 : ℤ) + X ^ 3 + X ^ 4 * C (5 : ℤ) - X ^ 5 * C (4 : ℤ) := by
    simp only [map_ofNat]; ring
  rw [hq, hr]
  ext n
  simp only [map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  by_cases hn : n < 6
  · interval_cases n <;> simp [a266616_closed]
  · rw [a266616_rec n (by omega)]
    simp only [if_pos (show 2 ≤ n by omega), if_pos (show 4 ≤ n by omega),
      if_pos (show 6 ≤ n by omega),
      if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 5 by omega)]
    ring
