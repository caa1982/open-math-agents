import OMAStatements.S_oeis_a318712
import Mathlib

open OMA.S_oeis_a318712

theorem a318_sh (p m s x : ℕ) (hk : m * s = p + 1) (hx : x < p) :
    shuffle m s x = (m * x) % p := by
  unfold shuffle
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · rw [h] at hk; omega
    · exact h
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hk; omega
    · exact h
  have hd := Nat.div_add_mod x s
  set q := x / s with hq
  set r := x % s with hr
  have hrs : r < s := Nat.mod_lt _ hs
  have hqm : q < m := by
    rw [hq, Nat.div_lt_iff_lt_mul hs, hk]; omega
  have e : m * x = p * q + (r * m + q) := by
    rw [← hd]
    have : m * (s * q + r) = (m * s) * q + r * m := by ring
    rw [this, hk]; ring
  have hlt : r * m + q < p := by
    obtain ⟨a, ha'⟩ : ∃ a, m = q + 1 + a := ⟨m - q - 1, by omega⟩
    obtain ⟨b, hb'⟩ : ∃ b, s = r + 1 + b := ⟨s - r - 1, by omega⟩
    have hk' : (q + 1 + a) * (r + 1 + b) = p + 1 := by rw [← ha', ← hb']; exact hk
    have hx' : (r + 1 + b) * q + r < p := by rw [← hb']; omega
    rw [ha']
    clear_value q r
    clear hk hd hq hr ha' hb' hqm hrs
    have e1 : (q + 1 + a) * (r + 1 + b) = (r + 1 + b) * q + r + 1 + b + a * (r + 1 + b) := by ring
    have e2 : r * (q + 1 + a) + q + 1 + a + (q + 1 + a) * b = (q + 1 + a) * (r + 1 + b) := by ring
    rcases Nat.eq_zero_or_pos a with ha | ha
    · rcases Nat.eq_zero_or_pos b with hb | hb
      · subst ha hb; nlinarith
      · have : 1 ≤ (q + 1 + a) * b := Nat.mul_pos (by omega) hb
        nlinarith
    · nlinarith
  rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

theorem a318_it (p m : ℕ) (hp : 2 ≤ p) (hm : m ∣ p + 1) :
    ∀ t, (shuffle m ((p + 1) / m))^[t] 1 = m ^ t % p := by
  have hk : m * ((p + 1) / m) = p + 1 := Nat.mul_div_cancel' hm
  intro t
  induction t with
  | zero => simp; rw [Nat.mod_eq_of_lt (by omega)]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, a318_sh p m _ _ hk (Nat.mod_lt _ (by omega)),
      pow_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_comm]

theorem a318_char (p : ℕ) (hp : 2 ≤ p) : isTerm (p + 1) ↔ ∃ m, m ∣ p + 1 ∧ 2 ≤ m ∧ m < p + 1 ∧
    m ^ (p - 1) % p = 1 ∧ ∀ t ∈ Finset.Ico 1 (p - 1), m ^ t % p ≠ 1 := by
  unfold isTerm
  rw [show p + 1 - 2 = p - 1 by omega]
  constructor
  · rintro ⟨m, hm, h2, h3, h4, h5⟩
    rw [Nat.mem_divisors] at hm
    refine ⟨m, hm.1, h2, h3, ?_, ?_⟩
    · rw [← a318_it p m hp hm.1]; exact h4
    · intro t ht; rw [← a318_it p m hp hm.1]; exact h5 t ht
  · rintro ⟨m, hm, h2, h3, h4, h5⟩
    refine ⟨m, Nat.mem_divisors.2 ⟨hm, by omega⟩, h2, h3, ?_, ?_⟩
    · rw [a318_it p m hp hm]; exact h4
    · intro t ht; rw [a318_it p m hp hm]; exact h5 t ht

theorem a318_prime (p m : ℕ) (hp : 2 ≤ p) (hm : m ∣ p + 1)
    (h5 : ∀ t ∈ Finset.Ico 1 (p - 1), m ^ t % p ≠ 1) : p.Prime := by
  by_contra hnp
  have hcop : Nat.Coprime m p := by
    have : Nat.Coprime (p + 1) p := by simp
    exact Nat.Coprime.coprime_dvd_left hm this
  have h1 := Nat.ModEq.pow_totient hcop
  have ht1 : 0 < p.totient := Nat.totient_pos.2 (by omega)
  have ht2 : p.totient < p := Nat.totient_lt p (by omega)
  have ht3 : p.totient ≠ p - 1 := fun h => hnp (Nat.totient_eq_iff_prime (by omega) |>.1 h)
  apply h5 p.totient (Finset.mem_Ico.2 ⟨ht1, by omega⟩)
  unfold Nat.ModEq at h1
  rw [h1, Nat.mod_eq_of_lt (by omega)]

theorem a318_E (p : ℕ) : isTerm (p + 1) ↔ isA225184 p ∧ p ≠ 2 := by
  by_cases hp : 2 ≤ p
  · rw [a318_char p hp]
    unfold isA225184
    constructor
    · rintro ⟨m, hm, h2, h3, h4, h5⟩
      have hpr := a318_prime p m hp hm h5
      refine ⟨⟨hpr, m, Nat.mem_divisors.2 ⟨hm, by omega⟩, h4, h5⟩, ?_⟩
      rintro rfl
      interval_cases m
      norm_num at hm
    · rintro ⟨⟨hpr, r, hr, h4, h5⟩, hp2⟩
      rw [Nat.mem_divisors] at hr
      have hr0 : r ≠ 0 := by rintro rfl; simp at hr
      have hrp : r ≤ p + 1 := Nat.le_of_dvd (by omega) hr.1
      refine ⟨r, hr.1, ?_, ?_, h4, h5⟩
      · by_contra hlt
        have : r = 1 := by omega
        subst this
        apply h5 1 (Finset.mem_Ico.2 ⟨le_refl 1, by omega⟩)
        rw [one_pow, Nat.mod_eq_of_lt (by omega)]
      · by_contra hlt
        have : r = p + 1 := by omega
        subst this
        apply h5 1 (Finset.mem_Ico.2 ⟨le_refl 1, by omega⟩)
        rw [pow_one, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · constructor
    · rintro ⟨m, hm, h2, h3, -⟩
      omega
    · rintro ⟨⟨hpr, -⟩, -⟩
      exact absurd hpr.two_le hp

theorem a318_T0 : ¬ isTerm 0 := by
  rintro ⟨m, hm, -⟩
  simp at hm

theorem a318_count (p : ℕ) :
    Nat.count isTerm (p + 1) + (if 2 < p then 1 else 0) = Nat.count isA225184 p := by
  rw [Nat.count_succ', if_neg a318_T0, add_zero]
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  have hf : (Finset.range p).filter (fun q => isTerm (q + 1)) =
      ((Finset.range p).filter isA225184).erase 2 := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range, a318_E]
    tauto
  rw [hf]
  have h2 : isA225184 2 := by
    refine ⟨Nat.prime_two, 1, by simp, by norm_num, ?_⟩
    intro t ht; simp at ht
  split_ifs with hp
  · exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨Finset.mem_range.2 hp, h2⟩)
  · rw [Finset.erase_eq_of_notMem (by simp only [Finset.mem_filter, Finset.mem_range]; omega)]
    rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a318712.main := by
  intro n hn k
  constructor
  · rintro ⟨hk, hc⟩
    obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := by
      rcases k with _ | p
      · exact absurd hk a318_T0
      · exact ⟨p, rfl⟩
    obtain ⟨hA, hp2⟩ := (a318_E p).1 hk
    have hp3 : 2 < p := by
      have := hA.1.two_le; omega
    have := a318_count p
    rw [if_pos hp3] at this
    exact ⟨p, rfl, hA, by omega⟩
  · rintro ⟨p, rfl, hA, hc⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : Nat.count isA225184 2 = 0 := by
        simp [Nat.count_succ, isA225184, Nat.not_prime_zero, Nat.not_prime_one]
      omega
    have hp3 : 2 < p := by
      have := hA.1.two_le; omega
    refine ⟨(a318_E p).2 ⟨hA, hp2⟩, ?_⟩
    have := a318_count p
    rw [if_pos hp3] at this
    omega
