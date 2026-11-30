import OMAStatements.S_oeis_a060393
import Mathlib

open OMA.S_oeis_a060393

namespace A060393P

lemma nonval (q : ℕ) (hq : q.Prime) : ∃ c : ℕ, ∀ k : ℕ, ¬ q ∣ k ^ 2 + k + c := by
  haveI := Fact.mk hq
  have hni : ¬ Function.Injective (fun x : ZMod q => x ^ 2 + x) := by
    intro h
    have h1 : (fun x : ZMod q => x ^ 2 + x) 0 = (fun x : ZMod q => x ^ 2 + x) (-1) := by ring
    have h2 := h h1
    have h3 : (1 : ZMod q) = 0 := by linear_combination h2
    exact one_ne_zero h3
  have hns : ¬ Function.Surjective (fun x : ZMod q => x ^ 2 + x) := by
    intro hs
    exact hni (Finite.injective_iff_surjective.2 hs)
  simp only [Function.Surjective, not_forall, not_exists] at hns
  obtain ⟨v, hv⟩ := hns
  refine ⟨(-v : ZMod q).val, fun k hk => ?_⟩
  apply hv (k : ZMod q)
  have h4 : ((k ^ 2 + k + (-v : ZMod q).val : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hk
  push_cast [ZMod.natCast_zmod_val] at h4
  linear_combination h4

lemma build (p : ℕ) (hp : p.Prime) : ∀ N : ℕ, ∃ m : ℕ, p ∣ m ∧
    ∀ q : ℕ, q.Prime → q < N → q ≠ p → ∀ k, ¬ q ∣ k ^ 2 + k + m := by
  intro N
  induction N with
  | zero => exact ⟨0, dvd_zero _, fun q _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨m, hpm, hm⟩ := ih
    by_cases hN : N.Prime ∧ N ≠ p
    · obtain ⟨c, hc⟩ := nonval N hN.1
      haveI := Fact.mk hN.1
      have hN2 := hN.1.two_le
      have hLne : ((p * (N - 1).factorial : ℕ) : ZMod N) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hd
        rcases (Nat.Prime.dvd_mul hN.1).1 hd with h | h
        · exact hN.2 ((Nat.prime_dvd_prime_iff_eq hN.1 hp).1 h)
        · have := (Nat.Prime.dvd_factorial hN.1).1 h
          omega
      set L := p * (N - 1).factorial with hL
      set t : ℕ := (((c : ZMod N) - m) * (L : ZMod N)⁻¹).val with ht
      have htL : ((m + t * L : ℕ) : ZMod N) = c := by
        push_cast
        rw [ht, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hLne]
        ring
      refine ⟨m + t * L, dvd_add hpm (dvd_mul_of_dvd_right (dvd_mul_right _ _) _), ?_⟩
      intro q hq hqN hqp k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hqN with h | h
      · have hqL : q ∣ t * L := dvd_mul_of_dvd_right
          (dvd_mul_of_dvd_right (Nat.dvd_factorial hq.pos (by omega)) _) _
        apply hm q hq h hqp k
        have : k ^ 2 + k + (m + t * L) = (k ^ 2 + k + m) + t * L := by ring
        rw [this] at hk
        exact (Nat.dvd_add_left hqL).1 hk
      · subst h
        apply hc k
        rw [← ZMod.natCast_eq_zero_iff] at hk ⊢
        push_cast at hk ⊢
        rw [← htL]
        push_cast
        linear_combination hk
    · refine ⟨m, hpm, fun q hq hqN hqp => hm q hq ?_ hqp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hqN with h | h
      · exact h
      · subst h
        exact absurd ⟨hq, hqp⟩ hN

lemma exists_m (p : ℕ) (hp : p.Prime) : ∃ m, 2 ≤ m ∧ IsSmallestEulerTrinomialPrime m p := by
  obtain ⟨m, hpm, hm⟩ := build p hp p
  have hf : p ∣ p * p.factorial := dvd_mul_right _ _
  have hpos : 0 < p * p.factorial := Nat.mul_pos hp.pos (Nat.factorial_pos _)
  have h2 := hp.two_le
  refine ⟨m + p * p.factorial, ?_, hp, 0, by simpa using dvd_add hpm hf, ?_⟩
  · have : p ≤ p * p.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    omega
  · rintro q hq ⟨j, hj⟩
    by_contra hlt
    push_neg at hlt
    have hqf : q ∣ p * p.factorial :=
      dvd_mul_of_dvd_right (Nat.dvd_factorial hq.pos hlt.le) _
    apply hm q hq hlt (by omega) j
    have : j ^ 2 + j + (m + p * p.factorial) = (j ^ 2 + j + m) + p * p.factorial := by ring
    rw [this] at hj
    exact (Nat.dvd_add_left hqf).1 hj

end A060393P

theorem OMA.solution : type_of% @OMA.S_oeis_a060393.main := by
  intro n hn
  intro p
  have hp : p.Prime := Nat.prime_nth_prime _
  classical
  have hex := A060393P.exists_m p hp
  obtain ⟨m0, hm0, hm0min⟩ : ∃ m0, (2 ≤ m0 ∧ IsSmallestEulerTrinomialPrime m0 p) ∧
      ∀ m < m0, ¬ (2 ≤ m ∧ IsSmallestEulerTrinomialPrime m p) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  obtain ⟨k1, hk1, -⟩ := hm0.2.2
  have hex2 : ∃ k, p ∣ k ^ 2 + k + m0 := ⟨k1, hk1⟩
  obtain ⟨k0, hk0, hk0min⟩ : ∃ k0, p ∣ k0 ^ 2 + k0 + m0 ∧ ∀ j < k0, ¬ p ∣ j ^ 2 + j + m0 :=
    ⟨Nat.find hex2, Nat.find_spec hex2, fun j hj => Nat.find_min hex2 hj⟩
  refine ⟨k0, ⟨m0, hm0.1, hm0.2, fun m' h2 hlt hS => hm0min m' hlt ⟨h2, hS⟩, hk0, hk0min⟩, ?_⟩
  rintro k ⟨m, h2, hS, hmin, hdk, hkmin⟩
  have hmm : m = m0 := by
    apply le_antisymm
    · by_contra h
      push_neg at h
      exact hmin m0 hm0.1 h hm0.2
    · by_contra h
      push_neg at h
      exact hm0min m h ⟨h2, hS⟩
  subst hmm
  apply le_antisymm
  · by_contra h
    push_neg at h
    exact hkmin k0 h hk0
  · by_contra h
    push_neg at h
    exact hk0min k h hdk
