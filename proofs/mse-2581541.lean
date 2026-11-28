import OMAStatements.S_mse_2581541
import Mathlib

open OMA.S_mse_2581541
open Filter

theorem div3 (n : ℕ) : 3 ^ (n + 1) ∣ 2 ^ (3 ^ n) + 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    have hz : ((2 : ℤ) ^ (3 ^ (n + 1)) + 1) =
        3 ^ (n + 2) * (t * (3 ^ (2 * n + 1) * t ^ 2 - 3 ^ (n + 1) * t + 1)) := by
      have hA : (2 : ℤ) ^ (3 ^ n) = 3 ^ (n + 1) * t - 1 := by
        have : ((2 ^ (3 ^ n) + 1 : ℕ) : ℤ) = ((3 ^ (n + 1) * t : ℕ) : ℤ) := by rw [ht]
        push_cast at this; linarith
      rw [pow_succ 3 n, pow_mul, hA]
      ring
    have : ((3 : ℤ) ^ (n + 2)) ∣ ((2 ^ (3 ^ (n + 1)) + 1 : ℕ) : ℤ) := by
      push_cast; rw [hz]; exact dvd_mul_right _ _
    exact_mod_cast this

theorem step2 (P : ℕ) (hP : 1 ≤ P) : collatzStep^[2] (2 * P - 1) = 3 * P - 1 := by
  show collatzStep (collatzStep (2 * P - 1)) = 3 * P - 1
  have h1 : collatzStep (2 * P - 1) = 6 * P - 2 := by
    unfold collatzStep; rw [if_neg (by omega)]; omega
  rw [h1]
  unfold collatzStep; rw [if_pos (by omega)]; omega

theorem csne (P : ℕ) (h3 : 3 ≤ P) (h2 : P % 2 = 0) : collatzStep (P - 1) ≠ 1 := by
  unfold collatzStep
  rw [if_neg (by omega)]
  omega

theorem traj (c R : ℕ) (hc : 1 ≤ c) : ∀ j, j ≤ R →
    collatzStep^[2 * j] (c * 2 ^ R - 1) = c * 3 ^ j * 2 ^ (R - j) - 1 := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [show 2 * (j + 1) = 2 + 2 * j by ring, Function.iterate_add_apply, ih (by omega)]
    obtain ⟨e, he⟩ : ∃ e, R - j = e + 1 := ⟨R - j - 1, by omega⟩
    rw [he, show R - (j + 1) = e by omega, pow_succ 2 e,
      show c * 3 ^ j * (2 ^ e * 2) = 2 * (c * 3 ^ j * 2 ^ e) by ring]
    rw [step2 _ (Nat.mul_pos (Nat.mul_pos hc (by positivity)) (by positivity))]
    rw [pow_succ 3 j]; ring_nf

theorem halve (m : ℕ) : ∀ i, i ≤ m → collatzStep^[i] (2 ^ m) = 2 ^ (m - i) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    rw [Function.iterate_succ_apply', ih (by omega)]
    obtain ⟨e, he⟩ : ∃ e, m - i = e + 1 := ⟨m - i - 1, by omega⟩
    rw [he, show m - (i + 1) = e by omega]
    have e2 : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
    rw [e2]
    unfold collatzStep
    rw [if_pos (Nat.mul_mod_right 2 _), Nat.mul_div_cancel_left _ (by norm_num)]

noncomputable def cc (n : ℕ) : ℕ := (2 ^ (3 ^ (n + 1)) + 1) / 3 ^ (n + 2)

theorem cc_spec (n : ℕ) : cc n * 3 ^ (n + 2) = 2 ^ (3 ^ (n + 1)) + 1 :=
  Nat.div_mul_cancel (div3 (n + 1))

theorem cc_pos (n : ℕ) : 1 ≤ cc n := by
  have := cc_spec n
  rcases Nat.eq_zero_or_pos (cc n) with h | h
  · rw [h, zero_mul] at this; exact absurd this.symm (Nat.succ_ne_zero _)
  · exact h

noncomputable def xx (n : ℕ) : ℕ := cc n * 2 ^ (n + 2) - 1

theorem traj_end (n : ℕ) : collatzStep^[2 * (n + 2)] (xx n) = 2 ^ (3 ^ (n + 1)) := by
  unfold xx
  rw [traj _ _ (cc_pos n) (n + 2) le_rfl, Nat.sub_self, pow_zero, mul_one, cc_spec,
    Nat.add_sub_cancel]

theorem reach (n : ℕ) : collatzStep^[2 * (n + 2) + 3 ^ (n + 1)] (xx n) = 1 := by
  rw [add_comm, Function.iterate_add_apply, traj_end, halve _ _ le_rfl, Nat.sub_self, pow_zero]

theorem nohit (n : ℕ) : ∀ k, k < 2 * (n + 2) + 3 ^ (n + 1) → collatzStep^[k] (xx n) ≠ 1 := by
  intro k hk
  have hc := cc_pos n
  rcases Nat.lt_or_ge k (2 * (n + 2)) with h | h
  · obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 2 ∧ k = 2 * j + r := ⟨k / 2, k % 2, by omega, by omega⟩
    have hj : j < n + 2 := by omega
    have ht := traj (cc n) (n + 2) hc j (by omega)
    have hbig : 3 ≤ cc n * 3 ^ j * 2 ^ (n + 2 - j) := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        have : 4 ≤ 2 ^ (n + 2) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simp only [pow_zero, mul_one, Nat.sub_zero]
        nlinarith
      · have h3 : 3 ≤ 3 ^ j := by
          calc 3 = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) h0
        have h2 : 1 ≤ 2 ^ (n + 2 - j) := Nat.one_le_two_pow
        have : 3 ≤ 3 ^ j * 2 ^ (n + 2 - j) := by nlinarith
        nlinarith
    interval_cases r
    · rw [add_zero]; unfold xx; rw [ht]
      generalize cc n * 3 ^ j * 2 ^ (n + 2 - j) = P at hbig ⊢
      omega
    · rw [show 2 * j + 1 = 1 + 2 * j by ring, Function.iterate_add_apply]
      unfold xx; rw [ht]
      show collatzStep _ ≠ 1
      apply csne _ hbig
      obtain ⟨e, he⟩ : ∃ e, n + 2 - j = e + 1 := ⟨n + 1 - j, by omega⟩
      rw [he, pow_succ, ← mul_assoc]
      exact Nat.mul_mod_left _ 2
  · obtain ⟨i, rfl⟩ : ∃ i, k = 2 * (n + 2) + i := ⟨k - 2 * (n + 2), by omega⟩
    rw [add_comm, Function.iterate_add_apply, traj_end, halve _ _ (by omega)]
    have : 1 ≤ 3 ^ (n + 1) - i := by omega
    have : 2 ≤ 2 ^ (3 ^ (n + 1) - i) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (3 ^ (n + 1) - i) := Nat.pow_le_pow_right (by norm_num) this
    omega

theorem delay_eq (n : ℕ) : delay (xx n) = 2 * (n + 2) + 3 ^ (n + 1) := by
  have h : ∃ k, collatzStep^[k] (xx n) = 1 := ⟨_, reach n⟩
  unfold delay
  rw [dif_pos h, Nat.find_eq_iff]
  exact ⟨reach n, nohit n⟩

theorem xx_lt (n : ℕ) : xx n < 2 ^ (3 ^ (n + 1) + 1 + (n + 2)) := by
  have h1 := cc_spec n
  have h3 : 1 ≤ 3 ^ (n + 2) := Nat.one_le_pow _ _ (by norm_num)
  have hc : cc n ≤ 2 ^ (3 ^ (n + 1)) + 1 := by nlinarith
  have h4 : 1 ≤ 2 ^ (3 ^ (n + 1)) := Nat.one_le_two_pow
  have hc' : cc n ≤ 2 ^ (3 ^ (n + 1) + 1) := by rw [pow_succ]; omega
  unfold xx
  have : cc n * 2 ^ (n + 2) ≤ 2 ^ (3 ^ (n + 1) + 1) * 2 ^ (n + 2) :=
    Nat.mul_le_mul_right _ hc'
  rw [pow_add 2 (3 ^ (n + 1) + 1) (n + 2)]
  have : 1 ≤ cc n * 2 ^ (n + 2) := Nat.mul_pos (cc_pos n) (by positivity)
  omega

theorem OMA.solution : type_of% @OMA.S_mse_2581541.main := by
  refine ⟨xx, fun n => ⟨?_, ⟨_, reach n⟩⟩, ?_⟩
  · have hc := cc_pos n
    have : 4 ≤ 2 ^ (n + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    unfold xx
    have : 4 ≤ cc n * 2 ^ (n + 2) := by nlinarith
    omega
  · apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    rw [delay_eq]
    have hpos : (0 : ℝ) < xx n := by
      have hc := cc_pos n
      have : 4 ≤ 2 ^ (n + 2) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 1 ≤ xx n := by
        unfold xx
        have : 4 ≤ cc n * 2 ^ (n + 2) := by nlinarith
        omega
      exact_mod_cast (show 0 < xx n by omega)
    have hlt : Real.logb 2 (xx n) < (3 ^ (n + 1) + 1 + (n + 2) : ℕ) := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) hpos, Real.rpow_natCast]
      exact_mod_cast xx_lt n
    push_cast at hlt ⊢
    linarith
