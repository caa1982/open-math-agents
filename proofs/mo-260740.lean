import OMAStatements.S_mo_260740
import Mathlib

open OMA.S_mo_260740

lemma hv15_dvd (n m : ℕ) (hn : 0 < n) (h0 : 0 < m) (h2 : m ≤ 2 * n) :
    m % n = 0 ↔ m = n ∨ m = 2 * n := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · subst h; omega
      · exact h
    have hc2 : c ≤ 2 := by
      by_contra hc'
      rw [not_le] at hc'
      have : n * 3 ≤ n * c := Nat.mul_le_mul_left n hc'
      omega
    interval_cases c <;> omega
  · rintro (h | h)
    · rw [h, Nat.mod_self]
    · rw [h, Nat.mul_mod_left]

lemma hv15_inner (n i : ℕ) (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) :
    ((Finset.Icc 2 (n + 1)).filter fun a => (i + a) % n = 0).card = 1 := by
  rw [Finset.card_eq_one]
  by_cases he : i = n - 1
  · refine ⟨n + 1, ?_⟩
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [hv15_dvd n (i + a) (by omega) (by omega) (by omega)] at h3
      omega
    · intro h
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [hv15_dvd n (i + a) (by omega) (by omega) (by omega)]
      omega
  · refine ⟨n - i, ?_⟩
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [hv15_dvd n (i + a) (by omega) (by omega) (by omega)] at h3
      omega
    · intro h
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [hv15_dvd n (i + a) (by omega) (by omega) (by omega)]
      omega

theorem OMA.solution : type_of% @OMA.S_mo_260740.main := by
  intro n hn
  unfold countAtLeastTwo
  have hf : ((Finset.Icc 1 (n - 1) ×ˢ Finset.Icc 2 (n + 1)).filter fun p =>
      ∀ k : ℕ, k < 2 → ((syzygy n p.1 p.2)^[k] p).1 ≠ 0)
      = (Finset.Icc 1 (n - 1) ×ˢ Finset.Icc 2 (n + 1)).filter fun p => (p.1 + p.2) % n ≠ 0 := by
    apply Finset.filter_congr
    intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    constructor
    · intro h
      have := h 1 (by norm_num)
      simpa [syzygy] using this
    · intro h k hk
      interval_cases k
      · simp; omega
      · simpa [syzygy] using h
  rw [hf, Finset.card_filter, Finset.sum_product]
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · have : n = 1 := by omega
    subst this
    simp
  · have key : ∀ i ∈ Finset.Icc 1 (n - 1),
        (∑ a ∈ Finset.Icc 2 (n + 1), if (i + a) % n ≠ 0 then 1 else 0) = n - 1 := by
      intro i hi
      simp only [Finset.mem_Icc] at hi
      rw [← Finset.card_filter]
      have htot := Finset.card_filter_add_card_filter_not
        (s := Finset.Icc 2 (n + 1)) (fun a => (i + a) % n = 0)
      rw [hv15_inner n i h2 hi.1 hi.2, Nat.card_Icc] at htot
      simp only [ne_eq]
      omega
    rw [Finset.sum_congr rfl key, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    rw [show n - 1 + 1 - 1 = n - 1 by omega]
    ring
