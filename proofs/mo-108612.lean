import OMAStatements.S_mo_108612
import Mathlib

open OMA.S_mo_108612

lemma dvd_fact (n x : ℕ) (hn : 0 < n) (hx : Nat.totient x = n) : x ∣ (2 * n).factorial := by
  have hx0 : x ≠ 0 := by
    rintro rfl; simp at hx; omega
  rw [← Nat.factorization_le_iff_dvd hx0 (Nat.factorial_ne_zero _), Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · set k := x.factorization p with hk
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0]; exact Nat.zero_le _
    have hd : p ^ k ∣ x := Nat.ordProj_dvd x p
    have ht : Nat.totient (p ^ k) ∣ n := hx ▸ Nat.totient_dvd_of_dvd hd
    rw [Nat.totient_prime_pow hp h0] at ht
    have hle : p ^ (k - 1) * (p - 1) ≤ n := Nat.le_of_dvd hn ht
    have hp2 := hp.two_le
    have hpk : p ^ k = p * p ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hb : p ^ k ≤ 2 * n := by
      rw [hpk]
      have : p ≤ 2 * (p - 1) := by omega
      calc p * p ^ (k - 1) ≤ 2 * (p - 1) * p ^ (k - 1) := Nat.mul_le_mul_right _ this
        _ = 2 * (p ^ (k - 1) * (p - 1)) := by ring
        _ ≤ 2 * n := by omega
    have hdf : p ^ k ∣ (2 * n).factorial := Nat.dvd_factorial (by positivity) hb
    exact (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp hdf
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem OMA.solution : type_of% @OMA.S_mo_108612.main := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · apply Set.Finite.subset (Set.finite_singleton 0)
    intro x hx
    simp only [Set.mem_setOf_eq, Nat.totient_eq_zero] at hx
    simp [hx]
  · apply Set.Finite.subset (Set.finite_Iic (2 * n).factorial)
    intro x hx
    have hx' : Nat.totient x = n := hx
    have hx0 : x ≠ 0 := by
      rintro rfl; simp at hx'; omega
    exact Nat.le_of_dvd (Nat.factorial_pos _) (dvd_fact n x hn hx')
