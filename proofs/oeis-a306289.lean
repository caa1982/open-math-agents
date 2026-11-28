import OMAStatements.S_oeis_a306289
import Mathlib

open OMA.S_oeis_a306289

theorem a306289_A7310_succ (n : ℕ) :
    A007310 (n + 1) = if n % 2 = 0 then 3 * n + 1 else 3 * n + 2 := by
  unfold A007310
  split_ifs <;> omega

theorem a306289_A306277_succ (k : ℕ) :
    A306277 (k + 1) = if k % 2 = 0 then 5 * k + 1 else 5 * k + 3 := by
  unfold A306277
  split_ifs <;> omega

theorem a306289_two_mul_dvd (p x : ℤ) (hp3 : IsCoprime p 3) (hp2 : IsCoprime 2 p) :
    2 * p ∣ x ↔ p ∣ 3 * x ∧ 2 ∣ x := by
  constructor
  · intro h
    exact ⟨Dvd.dvd.mul_left (dvd_trans (dvd_mul_left p 2) h) 3, dvd_trans (dvd_mul_right 2 p) h⟩
  · rintro ⟨h1, h2⟩
    exact hp2.mul_dvd h2 (hp3.dvd_of_dvd_mul_left h1)

theorem a306289_sameL (p N d d' : ℤ) (h3 : IsCoprime p 3) (h2 : IsCoprime 2 p)
    (e : 3 * d = p - N) (hd : 2 ∣ d) (hd' : ¬ 2 ∣ d') :
    p ∣ N ↔ 2 * p ∣ d ∨ 2 * p ∣ d' := by
  rw [a306289_two_mul_dvd p d h3 h2, a306289_two_mul_dvd p d' h3 h2, e,
    dvd_sub_right (dvd_refl p)]
  simp [hd, hd']

theorem a306289_diffL (p N d d' : ℤ) (h3 : IsCoprime p 3) (h2 : IsCoprime 2 p)
    (e : 3 * d' = 5 * p - N) (hd : ¬ 2 ∣ d) (hd' : 2 ∣ d') :
    p ∣ N ↔ 2 * p ∣ d ∨ 2 * p ∣ d' := by
  rw [a306289_two_mul_dvd p d h3 h2, a306289_two_mul_dvd p d' h3 h2, e,
    dvd_sub_right (Dvd.dvd.mul_left (dvd_refl p) 5)]
  simp [hd, hd']

theorem a306289_key (n k : ℕ) :
    A007310 (k + 1) ∣ A007310 (n + 1) ↔
      (n ≡ k [MOD A091999 (k + 1)] ∨ n ≡ A306277 (k + 1) [MOD A091999 (k + 1)]) := by
  unfold A091999
  rw [Nat.modEq_iff_dvd, Nat.modEq_iff_dvd, ← Int.natCast_dvd_natCast, a306289_A7310_succ n,
    a306289_A7310_succ k, a306289_A306277_succ k]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · obtain ⟨j, hj⟩ : ∃ j : ℤ, (k : ℤ) = 2 * j := ⟨(k / 2 : ℕ), by omega⟩
    have h3 : IsCoprime (3 * (k : ℤ) + 1) 3 := ⟨1, -(k : ℤ), by ring⟩
    have h2 : IsCoprime 2 (3 * (k : ℤ) + 1) := ⟨-3 * j, 1, by rw [hj]; ring⟩
    rw [if_pos hk, if_pos hk]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · rw [if_pos hn]
      push_cast
      exact a306289_sameL _ _ _ _ h3 h2 (by ring) (by omega) (by omega)
    · rw [if_neg (by omega)]
      push_cast
      exact a306289_diffL _ _ _ _ h3 h2 (by ring) (by omega) (by omega)
  · obtain ⟨j, hj⟩ : ∃ j : ℤ, (k : ℤ) = 2 * j + 1 := ⟨(k / 2 : ℕ), by omega⟩
    have h3 : IsCoprime (3 * (k : ℤ) + 2) 3 := ⟨-1, (k : ℤ) + 1, by ring⟩
    have h2 : IsCoprime 2 (3 * (k : ℤ) + 2) := ⟨-(3 * j + 2), 1, by rw [hj]; ring⟩
    rw [if_neg (show ¬ k % 2 = 0 by omega), if_neg (show ¬ k % 2 = 0 by omega)]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · rw [if_pos hn]
      push_cast
      exact a306289_diffL _ _ _ _ h3 h2 (by ring) (by omega) (by omega)
    · rw [if_neg (by omega)]
      push_cast
      exact a306289_sameL _ _ _ _ h3 h2 (by ring) (by omega) (by omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a306289.main := by
  intro n m hn hm hcond hmin
  have hpm : A007310 (m + 1) ∣ A007310 (n + 1) := (a306289_key n m).2 hcond
  have hN := a306289_A7310_succ n
  have hP := a306289_A7310_succ m
  unfold A306289
  have hN1 : A007310 (n + 1) ≠ 1 := by rw [hN]; split_ifs <;> omega
  have hq : (A007310 (n + 1)).minFac.Prime := Nat.minFac_prime hN1
  have hqN : (A007310 (n + 1)).minFac ∣ A007310 (n + 1) := Nat.minFac_dvd _
  have hqle : (A007310 (n + 1)).minFac ≤ A007310 (m + 1) :=
    Nat.minFac_le_of_dvd (by rw [hP]; split_ifs <;> omega) hpm
  generalize (A007310 (n + 1)).minFac = q at hq hqN hqle ⊢
  have hq2 : q % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ q := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h2
    subst this
    obtain ⟨c, hc⟩ := hqN
    rw [hN] at hc
    split_ifs at hc <;> omega
  have hq3 : q % 3 ≠ 0 := by
    intro h
    have h3 : 3 ∣ q := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 h3
    subst this
    obtain ⟨c, hc⟩ := hqN
    rw [hN] at hc
    split_ifs at hc <;> omega
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    omega
  have hkq : A007310 (q / 3 + 1) = q := by
    rw [a306289_A7310_succ]
    split_ifs <;> omega
  have hkm : q / 3 ≤ m := by
    by_contra h
    have := a306289_A7310_succ (q / 3)
    rw [hkq] at this
    split_ifs at this hP <;> omega
  rcases Nat.lt_or_ge (q / 3) m with h | h
  · exfalso
    exact hmin (q / 3) (by omega) h ((a306289_key n (q / 3)).1 (by rw [hkq]; exact hqN))
  · have : q / 3 = m := by omega
    rw [← hkq, this]
