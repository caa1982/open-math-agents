import OMAStatements.S_mo_453373
import Mathlib

open OMA.S_mo_453373

theorem pr_mul (a p n r : ℕ) : powerResidue a p (n + r) = (powerResidue a p r * powerResidue a p n) % p := by
  unfold powerResidue; rw [pow_add, Nat.mul_mod, mul_comm]

theorem pr_ord (a p n : ℕ) : powerResidue a p n = powerResidue a p (n % orderOf (a : ZMod p)) := by
  unfold powerResidue
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  rw [pow_mod_orderOf]

theorem key1 (p q b c : ℕ) (hq : q.Prime) (hpq : Nat.Coprime p q) (hb : b % q = 1) :
    (b * c % p) % q = c % q ↔ q ∣ b * c / p := by
  have e := Nat.mod_add_div (b * c) p
  rw [← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_zero_iff]
  have hb' : (b : ZMod q) = 1 := by
    rw [← Nat.mod_add_div b q, hb]; push_cast; simp
  have hp' : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hpq
  have e' : ((b * c % p : ℕ) : ZMod q) + (p : ZMod q) * ((b * c / p : ℕ) : ZMod q) = (c : ZMod q) := by
    have := congrArg (fun z : ℕ => (z : ZMod q)) e
    push_cast at this ⊢
    rw [hb'] at this
    linear_combination this
  constructor
  · intro h
    rw [h] at e'
    have : (p : ZMod q) * ((b * c / p : ℕ) : ZMod q) = 0 := by linear_combination e'
    exact (hp'.mul_right_eq_zero).mp this
  · intro h
    rw [h, mul_zero, add_zero] at e'
    exact e'

theorem pow3 (n : ℕ) : 3 ^ n % 13 = 1 ∨ 3 ^ n % 13 = 3 ∨ 3 ^ n % 13 = 9 := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h | h <;> rw [h] <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_453373.main := by
  refine ⟨fun a p q hp hq hpq ha => ?_, ?_⟩
  · have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have := Fact.mk hp
    have hne : (a : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; intro h; exact ha (Nat.mod_eq_zero_of_dvd h)
    have hpos : 0 < orderOf (a : ZMod p) :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, by omega, ZMod.pow_card_sub_one_eq_one hne⟩)
    have part1 : ∀ r, isPeriod a p q r ↔ carryCondition a p q r := by
      intro r
      constructor
      · intro h
        have h0 := h 0
        simp only [zero_add] at h0
        have hb : powerResidue a p r % q = 1 := by
          rw [h0]; unfold powerResidue
          rw [pow_zero, Nat.mod_eq_of_lt (show 1 < p by omega), Nat.mod_eq_of_lt (show 1 < q by omega)]
        refine ⟨hb, fun j _ => ?_⟩
        have hj := h j
        rw [pr_mul] at hj
        exact (key1 p q _ _ hq hcop hb).mp hj
      · rintro ⟨hb, hc⟩ n
        rw [pr_mul, pr_ord a p n]
        have := hc (n % orderOf (a : ZMod p)) (Nat.mod_lt _ hpos)
        exact (key1 p q _ _ hq hcop hb).mpr this
    refine ⟨part1, fun hsurj r => ?_⟩
    constructor
    · intro h
      obtain ⟨hb, hc⟩ := (part1 r).mp h
      set b := powerResidue a p r with hbdef
      have hbp : b < p := Nat.mod_lt _ (by omega)
      have hb0 : b ≠ 0 := by
        intro h0
        have : (p : ℕ) ∣ a ^ r := Nat.dvd_of_mod_eq_zero h0
        exact hne ((ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_of_dvd_pow this))
      have hb1 : b = 1 := by
        by_contra hne1
        have hb2 : 2 ≤ b := by omega
        set c := (p + b - 1) / b with hcdef
        have h1 : c * b ≤ p + b - 1 := Nat.div_mul_le_self _ _
        have h2 : p + b - 1 < c * b + b := by
          have e1 := Nat.div_add_mod (p + b - 1) b
          have e2 := Nat.mod_lt (p + b - 1) (show 0 < b by omega)
          rw [← hcdef] at e1
          rw [mul_comm c b]; omega
        obtain ⟨m, hm⟩ : ∃ m, m = c * b := ⟨_, rfl⟩
        rw [← hm] at h1 h2
        have hc1 : 1 ≤ c := by
          rcases Nat.eq_zero_or_pos c with h0 | h0
          · rw [h0, zero_mul] at hm; omega
          · exact h0
        have hc2 : c < p := by
          have : 2 * c ≤ c * b := by nlinarith
          omega
        obtain ⟨n, hn⟩ := hsurj c (by omega) hc2
        rw [pr_ord] at hn
        have := hc (n % orderOf (a : ZMod p)) (Nat.mod_lt _ hpos)
        rw [hn, show b * c = m by rw [hm, mul_comm],
          Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)] at this
        exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
      have hpow : (a : ZMod p) ^ r = 1 := by
        have : ((a ^ r : ℕ) : ZMod p) = ((a ^ r % p : ℕ) : ZMod p) := (ZMod.natCast_mod _ _).symm
        push_cast at this
        rw [this]
        have : a ^ r % p = 1 := hb1
        rw [this]; simp
      exact orderOf_dvd_of_pow_eq_one hpow
    · intro hd n
      have hpow : (a : ZMod p) ^ r = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
      have hr : powerResidue a p r = 1 := by
        unfold powerResidue
        have h1 := (ZMod.natCast_eq_natCast_iff' (a ^ r) 1 p).mp (by push_cast; exact hpow)
        rw [h1]
        exact Nat.mod_eq_of_lt (by omega)
      rw [pr_mul, hr, one_mul]
      unfold powerResidue
      rw [Nat.mod_mod]
  · refine ⟨?_, ?_⟩
    · rw [orderOf_eq_iff (by norm_num)]
      refine ⟨by decide, ?_⟩
      intro m hm hm0
      interval_cases m <;> decide
    · intro n
      unfold powerResidue
      have h1 := pow3 n
      have h2 := pow3 (n + 1)
      omega
