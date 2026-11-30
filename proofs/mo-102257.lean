import OMAStatements.S_mo_102257
import Mathlib

open OMA.S_mo_102257

/- Proof. Fix a prime p dividing m and represent the sequence a with a n = 1 and a i = 0 for
the other i by f, with integer values y x = f x. Reduced mod p, b x = y x is 1 when n divides x
and 0 otherwise. Take K = p^N larger than the degree of f. The K-th forward difference of f
vanishes; mod p all binomial coefficients C(K, k) with 0 < k < K vanish, so
b (x + K) = -(-1)^K b x. At x = 0 this gives b K = -(-1)^K, which is nonzero, so n divides
p^N and n is a power of p. Applying this to every prime factor of m (n > 1 has a unique prime
factor) shows that m is a power of the same prime. -/

lemma hv_fd (P : Polynomial ℚ) (K : ℕ) (hK : P.natDegree < K) (x : ℚ) :
    ∑ k ∈ Finset.range (K + 1), ((-1 : ℤ) ^ (K - k) * (K.choose k : ℤ)) • P.eval (x + k) = 0 := by
  have h1 := fwdDiff_iter_eq_sum_shift (h := (1 : ℚ)) P.eval K x
  have h2 := congr_fun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hK) x
  rw [h2] at h1
  simpa using h1.symm

lemma hv_key (n m : ℕ) (hn : 1 < n)
    (h : ∀ a : ℕ → ℤ, ∃ f : Polynomial ℚ, ∀ x : ℤ, ∃ y : ℤ,
      f.eval (x : ℚ) = (y : ℚ) ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ n → x ≡ (i : ℤ) [ZMOD (n : ℤ)] → y ≡ a i [ZMOD (m : ℤ)])
    (p : ℕ) (hp : p.Prime) (hpm : p ∣ m) : ∃ k, n = p ^ k := by
  haveI := Fact.mk hp
  obtain ⟨f, hf⟩ := h (fun i => if i = n then 1 else 0)
  choose y hy using hf
  have hpm' : (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hpm
  have hb : ∀ x : ℤ, ((y x : ℤ) : ZMod p) = if (n : ℤ) ∣ x then 1 else 0 := by
    intro x
    by_cases hx : (n : ℤ) ∣ x
    · rw [if_pos hx]
      have h1 := (hy x).2 n (by omega) le_rfl
        (by unfold Int.ModEq; rw [Int.emod_eq_zero_of_dvd hx, Int.emod_self])
      simp only at h1
      have h2 : (p : ℤ) ∣ y x - 1 := hpm'.trans (Int.ModEq.dvd h1.symm)
      have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd (y x - 1) p).mpr h2
      push_cast at h3
      exact sub_eq_zero.mp h3
    · rw [if_neg hx]
      have hn0 : (0 : ℤ) < n := by exact_mod_cast (by omega : 0 < n)
      have hr0 : 0 ≤ x % (n : ℤ) := Int.emod_nonneg x hn0.ne'
      have hrn : x % (n : ℤ) < n := Int.emod_lt_of_pos x hn0
      have hr1 : x % (n : ℤ) ≠ 0 := fun h0 => hx (Int.dvd_of_emod_eq_zero h0)
      have h1 := (hy x).2 (x % (n : ℤ)).toNat (by omega) (by omega)
        (by rw [Int.toNat_of_nonneg hr0]; exact (Int.mod_modEq x n).symm)
      have hne : (x % (n : ℤ)).toNat ≠ n := by omega
      simp only [if_neg hne] at h1
      have h2 : (p : ℤ) ∣ y x := hpm'.trans (Int.ModEq.dvd h1.symm |> fun h => by simpa using h)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (y x) p).mpr h2
  set N := f.natDegree
  have hK : f.natDegree < p ^ N := Nat.lt_pow_self hp.one_lt
  have hfd := hv_fd f (p ^ N) hK 0
  -- turn the rational identity into an integer one
  have hint : ∑ k ∈ Finset.range (p ^ N + 1),
      ((-1 : ℤ) ^ (p ^ N - k) * ((p ^ N).choose k : ℤ)) * y k = 0 := by
    have : ((∑ k ∈ Finset.range (p ^ N + 1),
        ((-1 : ℤ) ^ (p ^ N - k) * ((p ^ N).choose k : ℤ)) * y k : ℤ) : ℚ) = 0 := by
      push_cast
      rw [← hfd]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [zsmul_eq_mul, zero_add]
      have := (hy (k : ℤ)).1
      push_cast at this
      rw [this]
      push_cast
      ring
    exact_mod_cast this
  have hmod := congrArg (fun z : ℤ => (z : ZMod p)) hint
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Int.cast_zero] at hmod
  rw [Finset.sum_range_succ, Finset.sum_eq_single 0] at hmod
  · rw [hb, hb] at hmod
    simp only [Nat.cast_pow, dvd_zero, if_true, Nat.sub_self, pow_zero, Nat.choose_self,
      Nat.cast_one, mul_one, Nat.sub_zero, Nat.choose_zero_right, CharP.cast_eq_zero] at hmod
    by_contra hcon
    have hnd : ¬ (n : ℤ) ∣ ((p ^ N : ℕ) : ℤ) := by
      intro hd
      exact hcon ((Nat.dvd_prime_pow hp).mp (by exact_mod_cast hd) |>.imp fun k hk => hk.2)
    push_cast at hnd
    rw [if_neg hnd] at hmod
    simp at hmod
  · intro k hk hk0
    have hkK : k ≠ p ^ N := by have := Finset.mem_range.mp hk; omega
    have hdvd := Nat.Prime.dvd_choose_pow hp hk0 hkK
    have : (((p ^ N).choose k : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [this]
    simp
  · intro h0
    exact absurd (Finset.mem_range.mpr (pow_pos hp.pos N)) h0

theorem OMA.solution : type_of% @OMA.S_mo_102257.main := by
  intro n m hn hm h
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  obtain ⟨k, hk⟩ := hv_key n m hn h p hp hpm
  refine ⟨p, k, (Nat.primeFactorsList m).length, hp, hk, ?_⟩
  apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
  intro q hq hqm
  obtain ⟨k', hk'⟩ := hv_key n m hn h q hq hqm
  have hpn : p ∣ n := by
    rw [hk]
    exact dvd_pow_self p (by rintro rfl; simp at hk; omega)
  rw [hk'] at hpn
  exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpn)).symm
