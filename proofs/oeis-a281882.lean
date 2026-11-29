import OMAStatements.S_oeis_a281882
import Mathlib

open OMA.S_oeis_a281882

lemma sig (p : ℕ) (hp : p.Prime) : ArithmeticFunction.sigma 1 p = p + 1 := by
  have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  rw [pow_one] at this
  rw [this]; simp [Finset.sum_range_succ]; ring

lemma card_one (o : ℕ) (h : o.divisors.card = 1) : o = 1 := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h
  have ho : o ≠ 0 := by rintro rfl; simp at hx
  have h1 : 1 ∈ o.divisors := by simp [ho]
  have h2 : o ∈ o.divisors := by simp [ho]
  rw [hx, Finset.mem_singleton] at h1 h2
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a281882.main := by
  intro p hp
  unfold IsTerm
  rw [sig p hp]
  constructor
  · intro h
    rcases hp.eq_two_or_odd' with rfl | hodd
    · left; rfl
    right
    obtain ⟨k, o, ho, he⟩ := Nat.exists_eq_two_pow_mul_odd (n := p + 1) (by omega)
    have hk : k ≠ 0 := by
      rintro rfl
      rw [pow_zero, one_mul] at he
      obtain ⟨j, hj⟩ := hodd
      obtain ⟨i, hi⟩ := ho
      omega
    have hcop : Nat.Coprime (2 ^ k) o :=
      Nat.Coprime.pow_left k (Nat.coprime_two_left.2 ho)
    rw [he, Nat.Coprime.card_divisors_mul hcop] at h
    have h2k : (2 ^ k).divisors.card = k + 1 := by
      simp [Nat.divisors_prime_pow Nat.prime_two]
    rw [h2k] at h
    rcases Nat.prime_mul_iff.1 h with ⟨hk1, h1⟩ | ⟨_, h1⟩
    · have ho1 := card_one o h1
      subst ho1
      rw [mul_one] at he
      have hpk : (2 ^ k - 1).Prime := by rw [← he]; simpa using hp
      have hkp : k.Prime := (Nat.prime_of_pow_sub_one_prime
        (by rintro rfl; norm_num at hpk) hpk).2
      have hk2 : k = 2 := by
        rcases hkp.eq_two_or_odd' with h2 | ⟨j, hj⟩
        · exact h2
        · exfalso
          have : 2 ∣ k + 1 := ⟨j + 1, by omega⟩
          have := (Nat.Prime.eq_one_or_self_of_dvd hk1 2 this)
          have := hkp.two_le
          omega
      subst hk2
      omega
    · omega
  · rintro (rfl | rfl) <;> decide
