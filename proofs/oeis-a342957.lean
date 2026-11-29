import OMAStatements.S_oeis_a342957
import Mathlib

open OMA.S_oeis_a342957

theorem OMA.solution : type_of% @OMA.S_oeis_a342957.main := by
  refine ⟨fun n p q hp hq h => ?_, fun hG n hn => ?_⟩
  · have hsum : (p * q).primeFactorsList.sum = p + q := by
      rw [(Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero).sum_eq, List.sum_append,
        Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]
      simp
    have hA : A342956 (p * q) = n := by
      unfold A342956
      rw [hsum, ← h, ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two]
    refine ⟨hA, Nat.sInf_le ⟨Nat.mul_pos hp.pos hq.pos, hA⟩, ?_⟩
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have hn : 2 ≤ n := by
      by_contra hc
      interval_cases n <;> simp at h <;> omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h4 : (4 : ℤ) * (p * q) ≤ ((p : ℤ) + q) ^ 2 := by nlinarith [sq_nonneg ((p : ℤ) - q)]
    have h4' : 4 * (p * q) ≤ (p + q) ^ 2 := by exact_mod_cast h4
    have he : (p + q) ^ 2 = 4 * 2 ^ (2 * (m + 2) - 2) := by
      rw [← h, show 2 * (m + 2) - 2 = 2 * m + 2 by omega]; ring
    omega
  · have h4 : 2 < 2 ^ n := by
      calc 2 < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    obtain ⟨p, q, hp, hq, he⟩ := hG (2 ^ n) h4 (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    exact ⟨p, q, hp, hq, he⟩
