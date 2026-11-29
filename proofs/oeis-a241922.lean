import OMAStatements.S_oeis_a241922
import Mathlib

open OMA.S_oeis_a241922

namespace OMA.S14D

open ArithmeticFunction

theorem omega_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : cardFactors (q * p) = 2 := by
  rw [cardFactors_mul hq.ne_zero hp.ne_zero, cardFactors_apply_prime hp,
    cardFactors_apply_prime hq]

theorem witness {m p q : ℕ} (hm : 2 ≤ m) (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hs : p + q = 2 * m) :
    (q - p) / 2 < m ^ 2 ∧ cardFactors (m ^ 2 - ((q - p) / 2) ^ 2) = 2 := by
  have hk : (q - p) / 2 = m - p := by omega
  have hp2 := hp.two_le
  rw [hk]
  have hmm : m ≤ m ^ 2 := by nlinarith
  refine ⟨by omega, ?_⟩
  rw [Nat.sq_sub_sq, show m + (m - p) = q by omega, show m - (m - p) = p by omega]
  exact omega_pq hp hq

theorem charac (m : ℕ) (hm : 2 ≤ m) :
    (∃ k, k < m ^ 2 ∧ cardFactors (m ^ 2 - k ^ 2) = 2) ↔
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m) ∨ Nat.IsSemiprime (2 * m - 1) := by
  constructor
  · rintro ⟨k, _, hk⟩
    rcases Nat.lt_or_ge k m with hkm | hkm
    · rw [Nat.sq_sub_sq] at hk
      rw [cardFactors_mul (by omega) (by omega)] at hk
      have h1 : 0 < cardFactors (m + k) := cardFactors_pos_iff_one_lt.mpr (by omega)
      rcases (show cardFactors (m - k) = 0 ∨ cardFactors (m - k) = 1 by omega) with h0 | h0
      · have h0' := h0
        rw [cardFactors_eq_zero_iff_eq_zero_or_one] at h0
        right
        refine ⟨by omega, ?_⟩
        rw [show 2 * m - 1 = m + k by omega]
        omega
      · left
        have h1' : cardFactors (m + k) = 1 := by omega
        rw [cardFactors_eq_one_iff_prime] at h0 h1'
        exact ⟨m - k, m + k, h0, h1', by omega⟩
    · have : m ^ 2 - k ^ 2 = 0 := by
        have : m ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hkm 2
        omega
      rw [this] at hk
      simp at hk
  · rintro (⟨p, q, hp, hq, hs⟩ | ⟨h0, h2⟩)
    · rcases le_total p q with hpq | hpq
      · exact ⟨_, witness hm hp hq hpq hs⟩
      · exact ⟨_, witness hm hq hp hpq (by omega)⟩
    · have hmm : m ≤ m ^ 2 := by nlinarith
      refine ⟨m - 1, by omega, ?_⟩
      rw [Nat.sq_sub_sq, show m + (m - 1) = 2 * m - 1 by omega, show m - (m - 1) = 1 by omega,
        mul_one]
      exact h2

end OMA.S14D

open OMA.S14D in
theorem OMA.solution : type_of% @OMA.S_oeis_a241922.main := by
  intro m hm
  refine ⟨?_, ?_⟩
  · rw [← charac m hm]
    unfold a
    split_ifs with h
    · simp only [ne_eq, h, iff_true]
      intro h2
      have h3 : Nat.find h ≤ 1 := by
        by_contra h4
        push Not at h4
        nlinarith
      interval_cases (Nat.find h) <;> omega
    · simp [h]
  · intro p q hp hq hpq hs
    have hw := witness hm hp hq hpq hs
    have h : ∃ k, k < m ^ 2 ∧ ArithmeticFunction.cardFactors (m ^ 2 - k ^ 2) = 2 := ⟨_, hw⟩
    unfold a
    rw [dif_pos h]
    exact Nat.pow_le_pow_left (Nat.find_min' h hw) 2
