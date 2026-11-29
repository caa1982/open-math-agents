import OMAStatements.S_oeis_a187767
import Mathlib

open OMA.S_oeis_a187767
open ArithmeticFunction

def e2 : ArithmeticFunction ℤ := ⟨fun n => if n = 2 then 1 else 0, rfl⟩

noncomputable def nu : ArithmeticFunction ℤ :=
  oddTerms moebius * (zeta : ArithmeticFunction ℤ)

lemma nu_apply (n : ℕ) : nu n = ∑ i ∈ n.divisors, oddTerms moebius i := coe_mul_zeta_apply

lemma ot_apply (f : ArithmeticFunction ℤ) (n : ℕ) : oddTerms f n = if Odd n then f n else 0 := rfl

lemma odd_nd (n : ℕ) (ho : Odd n) : ¬ 2 ∣ n := by
  rintro ⟨k, hk⟩; obtain ⟨j, hj⟩ := ho; omega

lemma nu_odd (n : ℕ) (hn : Odd n) : nu n = if n = 1 then 1 else 0 := by
  rw [nu_apply]
  have : ∀ i ∈ n.divisors, oddTerms moebius i = moebius i := fun i hi => by
    rw [ot_apply, if_pos (Odd.of_dvd_nat hn (Nat.dvd_of_mem_divisors hi))]
  rw [Finset.sum_congr rfl this, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]

lemma nu_even (m : ℕ) : nu (2 * m) = nu m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  rw [nu_apply, nu_apply]
  symm
  apply Finset.sum_subset (Nat.divisors_subset_of_dvd (by omega) (dvd_mul_left m 2))
  intro e he hne
  rw [ot_apply, if_neg]
  intro hodd
  apply hne
  rw [Nat.mem_divisors] at he ⊢
  refine ⟨Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_two_right.2 hodd) (by simpa [mul_comm] using he.1), by omega⟩

lemma mul_e2 (f : ArithmeticFunction ℤ) (n : ℕ) :
    (f * e2) n = if 2 ∣ n then f (n / 2) else 0 := by
  rw [mul_apply]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [Finset.sum_eq_single (m, 2)]
    · simp [e2]
    · rintro ⟨x, y⟩ hb hne
      rw [Nat.mem_divisorsAntidiagonal] at hb
      show f x * (if y = 2 then 1 else 0) = 0
      split_ifs with hy
      · subst hy
        exfalso; apply hne
        have : x = m := by omega
        rw [this]
      · simp
    · intro hn
      rw [Nat.mem_divisorsAntidiagonal] at hn
      have hm : m = 0 := by
        by_contra h0; exact hn ⟨by ring, by omega⟩
      subst hm
      simp
  · apply Finset.sum_eq_zero
    rintro ⟨x, y⟩ hb
    rw [Nat.mem_divisorsAntidiagonal] at hb
    show f x * (if y = 2 then 1 else 0) = 0
    split_ifs with hy
    · subst hy; exact absurd ⟨x, by rw [← hb.1]; ring⟩ h
    · simp

lemma nu_rec : nu = 1 + nu * e2 := by
  ext n
  rw [ArithmeticFunction.add_apply, ArithmeticFunction.one_apply, mul_e2]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ho
  · rw [show m + m = 2 * m by ring, nu_even, if_pos (dvd_mul_right 2 m),
      show 2 * m / 2 = m by omega]
    rw [if_neg (by omega)]
    ring
  · rw [nu_odd n ho, if_neg (odd_nd n ho)]
    ring

lemma T_rec (n : ℕ) :
    ∑ d ∈ n.divisors, (oddTerms moebius * binaryWords) d =
      binaryWords n + if 2 ∣ n then
        ∑ d ∈ (n / 2).divisors, (oddTerms moebius * binaryWords) d else 0 := by
  have key : (oddTerms moebius * binaryWords) * (zeta : ArithmeticFunction ℤ) =
      binaryWords + ((oddTerms moebius * binaryWords) * (zeta : ArithmeticFunction ℤ)) * e2 := by
    have h1 : (oddTerms moebius * binaryWords) * (zeta : ArithmeticFunction ℤ) =
        binaryWords * nu := by unfold nu; ring
    rw [h1]
    conv_lhs => rw [nu_rec]
    ring
  have := congrArg (fun F => F n) key
  simp only [ArithmeticFunction.add_apply, mul_e2] at this
  rw [coe_mul_zeta_apply, coe_mul_zeta_apply] at this
  exact this

lemma bw (n : ℕ) (hn : 1 ≤ n) : binaryWords n = 2 ^ (n - 1) := by
  show (if n = 0 then 0 else (2:ℤ)^(n-1)) = _
  rw [if_neg (by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a187767.main := by
  refine ⟨?_, ?_, ?_⟩
  · unfold cyclicPatternCount
    rw [T_rec, bw 1 le_rfl, if_neg (by norm_num)]
    norm_num
  · intro n hn ho
    unfold cyclicPatternCount
    rw [T_rec, bw n hn, if_neg (odd_nd n ho)]
    ring
  · intro n hn he
    unfold cyclicPatternCount
    rw [T_rec, bw n hn, if_pos (even_iff_two_dvd.1 he)]
    ring
