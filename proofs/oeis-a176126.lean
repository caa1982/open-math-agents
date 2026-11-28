import OMAStatements.S_oeis_a176126
import Mathlib

open OMA.S_oeis_a176126

theorem numlem (m : ℕ) (hm : 1 ≤ m) (P Q g : ℤ) (hQ : 0 < Q)
    (hP : (m : ℤ) * (m + 1) - 4 = g * P) (hQ' : (m : ℤ) * (m + 1) = g * Q) (hc : IsCoprime P Q) :
    a m = P := by
  have hm0 : m ≠ 0 := by omega
  simp only [a, hm0, if_false]
  have hP' : (m : ℚ) * (m + 1) - 4 = g * P := by exact_mod_cast hP
  have hQ'' : (m : ℚ) * (m + 1) = g * Q := by exact_mod_cast hQ'
  have hQq : (0 : ℚ) < Q := by exact_mod_cast hQ
  have hmq : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have e : -A127276 m / A001788 m = (P : ℚ) / (Q : ℚ) := by
    have hA : A001788 m ≠ 0 := by unfold A001788; positivity
    rw [div_eq_div_iff hA hQq.ne']
    unfold A127276 A001788
    linear_combination ((2 : ℚ) ^ m / 4) * ((Q : ℚ) * hP' - (P : ℚ) * hQ'')
  rw [e]
  exact Rat.num_div_eq_of_coprime hQ (Int.isCoprime_iff_gcd_eq_one.mp hc)

def w (m : ℕ) : ℤ := if m % 4 = 0 ∨ m % 4 = 3 then 1 else 2

theorem key (m : ℕ) : 4 * a m = ((m : ℤ) ^ 2 + m - 4) * w m := by
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; simp [a, w]
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 4 ∧ m = 4 * t + r := ⟨m / 4, m % 4, by omega, by omega⟩
  have hw : w (4 * t + r) = w r := by
    unfold w; rw [show (4 * t + r) % 4 = r % 4 by omega]
  rw [hw]
  interval_cases r
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [numlem _ hm (4 * ((s : ℤ) + 1) ^ 2 + (s + 1) - 1) (4 * ((s : ℤ) + 1) ^ 2 + (s + 1)) 4
      (by positivity) (by push_cast; ring) (by push_cast; ring)
      ⟨-1, 1, by ring⟩]
    simp only [w]; norm_num; push_cast; ring
  · rw [numlem _ hm (8 * (t : ℤ) ^ 2 + 6 * t - 1) (8 * (t : ℤ) ^ 2 + 6 * t + 1) 2
      (by positivity) (by push_cast; ring) (by push_cast; ring)
      ⟨4 * (t : ℤ) ^ 2 + 3 * t, -(4 * (t : ℤ) ^ 2 + 3 * t - 1), by ring⟩]
    simp only [w]; norm_num; push_cast; ring
  · rw [numlem _ hm (8 * (t : ℤ) ^ 2 + 10 * t + 1) (8 * (t : ℤ) ^ 2 + 10 * t + 3) 2
      (by positivity) (by push_cast; ring) (by push_cast; ring)
      ⟨4 * (t : ℤ) ^ 2 + 5 * t + 1, -(4 * (t : ℤ) ^ 2 + 5 * t), by ring⟩]
    simp only [w]; norm_num; push_cast; ring
  · rw [numlem _ hm (4 * (t : ℤ) ^ 2 + 7 * t + 2) (4 * (t : ℤ) ^ 2 + 7 * t + 3) 4
      (by positivity) (by push_cast; ring) (by push_cast; ring)
      ⟨-1, 1, by ring⟩]
    simp only [w]; norm_num; push_cast; ring

theorem wv (t c : ℕ) : w (4 * t + c) = w c := by
  unfold w; rw [show (4 * t + c) % 4 = c % 4 by omega]

theorem OMA.solution : type_of% @OMA.S_oeis_a176126.main := by
  intro n hn
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 4 ∧ n = 4 * t + r + 9 := ⟨(n - 9) / 4, (n - 9) % 4, by omega, by omega⟩
  suffices h4 : 4 * a (4 * t + r + 9) = 4 * (3 * a (4 * t + r + 9 - 1) - 6 * a (4 * t + r + 9 - 2) +
      10 * a (4 * t + r + 9 - 3) - 12 * a (4 * t + r + 9 - 4) + 12 * a (4 * t + r + 9 - 5) -
      10 * a (4 * t + r + 9 - 6) + 6 * a (4 * t + r + 9 - 7) - 3 * a (4 * t + r + 9 - 8) +
      a (4 * t + r + 9 - 9)) by omega
  interval_cases r
  · -- r = 0
    rw [show 4 * t + 0 + 9 = 4 * t + 9 by omega, show 4 * t + 0 + 9 - 1 = 4 * t + 8 by omega, show 4 * t + 0 + 9 - 2 = 4 * t + 7 by omega, show 4 * t + 0 + 9 - 3 = 4 * t + 6 by omega, show 4 * t + 0 + 9 - 4 = 4 * t + 5 by omega, show 4 * t + 0 + 9 - 5 = 4 * t + 4 by omega, show 4 * t + 0 + 9 - 6 = 4 * t + 3 by omega, show 4 * t + 0 + 9 - 7 = 4 * t + 2 by omega, show 4 * t + 0 + 9 - 8 = 4 * t + 1 by omega, show 4 * t + 0 + 9 - 9 = 4 * t + 0 by omega]
    have k0 := key (4 * t + 9)
    rw [wv] at k0
    have k1 := key (4 * t + 8)
    rw [wv] at k1
    have k2 := key (4 * t + 7)
    rw [wv] at k2
    have k3 := key (4 * t + 6)
    rw [wv] at k3
    have k4 := key (4 * t + 5)
    rw [wv] at k4
    have k5 := key (4 * t + 4)
    rw [wv] at k5
    have k6 := key (4 * t + 3)
    rw [wv] at k6
    have k7 := key (4 * t + 2)
    rw [wv] at k7
    have k8 := key (4 * t + 1)
    rw [wv] at k8
    have k9 := key (4 * t + 0)
    rw [wv] at k9
    simp only [w] at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9
    norm_num at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9
    push_cast at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9
    linear_combination (1) * k0 + (-3) * k1 + (6) * k2 + (-10) * k3 + (12) * k4 + (-12) * k5 + (10) * k6 + (-6) * k7 + (3) * k8 + (-1) * k9
  · -- r = 1
    rw [show 4 * t + 1 + 9 = 4 * t + 10 by omega, show 4 * t + 1 + 9 - 1 = 4 * t + 9 by omega, show 4 * t + 1 + 9 - 2 = 4 * t + 8 by omega, show 4 * t + 1 + 9 - 3 = 4 * t + 7 by omega, show 4 * t + 1 + 9 - 4 = 4 * t + 6 by omega, show 4 * t + 1 + 9 - 5 = 4 * t + 5 by omega, show 4 * t + 1 + 9 - 6 = 4 * t + 4 by omega, show 4 * t + 1 + 9 - 7 = 4 * t + 3 by omega, show 4 * t + 1 + 9 - 8 = 4 * t + 2 by omega, show 4 * t + 1 + 9 - 9 = 4 * t + 1 by omega]
    have k0 := key (4 * t + 10)
    rw [wv] at k0
    have k1 := key (4 * t + 9)
    rw [wv] at k1
    have k2 := key (4 * t + 8)
    rw [wv] at k2
    have k3 := key (4 * t + 7)
    rw [wv] at k3
    have k4 := key (4 * t + 6)
    rw [wv] at k4
    have k5 := key (4 * t + 5)
    rw [wv] at k5
    have k6 := key (4 * t + 4)
    rw [wv] at k6
    have k7 := key (4 * t + 3)
    rw [wv] at k7
    have k8 := key (4 * t + 2)
    rw [wv] at k8
    have k9 := key (4 * t + 1)
    rw [wv] at k9
    simp only [w] at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9
    norm_num at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9
    push_cast at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9
    linear_combination (1) * k0 + (-3) * k1 + (6) * k2 + (-10) * k3 + (12) * k4 + (-12) * k5 + (10) * k6 + (-6) * k7 + (3) * k8 + (-1) * k9
  · -- r = 2
    rw [show 4 * t + 2 + 9 = 4 * t + 11 by omega, show 4 * t + 2 + 9 - 1 = 4 * t + 10 by omega, show 4 * t + 2 + 9 - 2 = 4 * t + 9 by omega, show 4 * t + 2 + 9 - 3 = 4 * t + 8 by omega, show 4 * t + 2 + 9 - 4 = 4 * t + 7 by omega, show 4 * t + 2 + 9 - 5 = 4 * t + 6 by omega, show 4 * t + 2 + 9 - 6 = 4 * t + 5 by omega, show 4 * t + 2 + 9 - 7 = 4 * t + 4 by omega, show 4 * t + 2 + 9 - 8 = 4 * t + 3 by omega, show 4 * t + 2 + 9 - 9 = 4 * t + 2 by omega]
    have k0 := key (4 * t + 11)
    rw [wv] at k0
    have k1 := key (4 * t + 10)
    rw [wv] at k1
    have k2 := key (4 * t + 9)
    rw [wv] at k2
    have k3 := key (4 * t + 8)
    rw [wv] at k3
    have k4 := key (4 * t + 7)
    rw [wv] at k4
    have k5 := key (4 * t + 6)
    rw [wv] at k5
    have k6 := key (4 * t + 5)
    rw [wv] at k6
    have k7 := key (4 * t + 4)
    rw [wv] at k7
    have k8 := key (4 * t + 3)
    rw [wv] at k8
    have k9 := key (4 * t + 2)
    rw [wv] at k9
    simp only [w] at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9
    norm_num at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9
    push_cast at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9
    linear_combination (1) * k0 + (-3) * k1 + (6) * k2 + (-10) * k3 + (12) * k4 + (-12) * k5 + (10) * k6 + (-6) * k7 + (3) * k8 + (-1) * k9
  · -- r = 3
    rw [show 4 * t + 3 + 9 = 4 * t + 12 by omega, show 4 * t + 3 + 9 - 1 = 4 * t + 11 by omega, show 4 * t + 3 + 9 - 2 = 4 * t + 10 by omega, show 4 * t + 3 + 9 - 3 = 4 * t + 9 by omega, show 4 * t + 3 + 9 - 4 = 4 * t + 8 by omega, show 4 * t + 3 + 9 - 5 = 4 * t + 7 by omega, show 4 * t + 3 + 9 - 6 = 4 * t + 6 by omega, show 4 * t + 3 + 9 - 7 = 4 * t + 5 by omega, show 4 * t + 3 + 9 - 8 = 4 * t + 4 by omega, show 4 * t + 3 + 9 - 9 = 4 * t + 3 by omega]
    have k0 := key (4 * t + 12)
    rw [wv] at k0
    have k1 := key (4 * t + 11)
    rw [wv] at k1
    have k2 := key (4 * t + 10)
    rw [wv] at k2
    have k3 := key (4 * t + 9)
    rw [wv] at k3
    have k4 := key (4 * t + 8)
    rw [wv] at k4
    have k5 := key (4 * t + 7)
    rw [wv] at k5
    have k6 := key (4 * t + 6)
    rw [wv] at k6
    have k7 := key (4 * t + 5)
    rw [wv] at k7
    have k8 := key (4 * t + 4)
    rw [wv] at k8
    have k9 := key (4 * t + 3)
    rw [wv] at k9
    simp only [w] at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9
    norm_num at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9
    push_cast at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9
    linear_combination (1) * k0 + (-3) * k1 + (6) * k2 + (-10) * k3 + (12) * k4 + (-12) * k5 + (10) * k6 + (-6) * k7 + (3) * k8 + (-1) * k9
