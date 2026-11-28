import OMAStatements.S_oeis_a073610
import Mathlib

open OMA.S_oeis_a073610

theorem OMA.solution : type_of% @OMA.S_oeis_a073610.main := by
  intro k
  unfold a
  split_ifs with h
  · have e : ((Finset.range (2 * k + 1)).filter
        (fun p => Nat.Prime p ∧ Nat.Prime (2 * k + 1 - p))) = {2, 2 * k - 1} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      have h2 := h.two_le
      constructor
      · rintro ⟨hlt, hp, hq⟩
        rcases hp.eq_two_or_odd with e1 | e1
        · left; exact e1
        · rcases hq.eq_two_or_odd with e2 | e2
          · right; omega
          · omega
      · rintro (e1 | e1)
        · subst e1
          refine ⟨by omega, Nat.prime_two, ?_⟩
          have : 2 * k + 1 - 2 = 2 * k - 1 := by omega
          rw [this]; exact h
        · subst e1
          refine ⟨by omega, h, ?_⟩
          have : 2 * k + 1 - (2 * k - 1) = 2 := by omega
          rw [this]; exact Nat.prime_two
    rw [e, Finset.card_pair (by omega)]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro p hlt ⟨hp, hq⟩
    simp only [Finset.mem_range] at hlt
    rcases hp.eq_two_or_odd with e1 | e1
    · subst e1
      have : 2 * k + 1 - 2 = 2 * k - 1 := by omega
      rw [this] at hq; exact h hq
    · rcases hq.eq_two_or_odd with e2 | e2
      · have : p = 2 * k - 1 := by omega
        subst this; exact h hp
      · omega
