import OMAStatements.S_oeis_a306270
import Mathlib

open OMA.S_oeis_a306270

theorem modp (p q N : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hb : ∀ b : ℕ, b.Coprime (p * q) → b ^ N ≡ 1 [MOD (p * q) ^ 2]) : p - 1 ∣ N := by
  haveI := Fact.mk hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  let x := Nat.chineseRemainder hcop (g : ZMod p).val 1
  have hx1 : (x : ℕ) ≡ (g : ZMod p).val [MOD p] := x.2.1
  have hx2 : (x : ℕ) ≡ 1 [MOD q] := x.2.2
  have hxp : ((x : ℕ) : ZMod p) = g := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hx1, ZMod.natCast_zmod_val]
  have hxq : ((x : ℕ) : ZMod q) = 1 := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hx2, Nat.cast_one]
  have c1 : Nat.Coprime x p := by
    rw [← ZMod.isUnit_iff_coprime, hxp]; exact g.isUnit
  have c2 : Nat.Coprime x q := by
    rw [← ZMod.isUnit_iff_coprime, hxq]; exact isUnit_one
  have h := hb x (Nat.Coprime.mul_right c1 c2)
  have h' : (x : ℕ) ^ N ≡ 1 [MOD p] := Nat.ModEq.of_dvd ⟨p * q ^ 2, by ring⟩ h
  have h'' : ((g : ZMod p)) ^ N = 1 := by
    rw [← hxp]
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h'
    push_cast at this
    exact this
  have hgN : g ^ N = 1 := by
    apply Units.ext; push_cast; exact h''
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one hgN

theorem final (a c : ℕ) (ha : 0 < a) (hlt : a < c) (hp : (a + 1).Prime) (hq : (c + 1).Prime)
    (h1 : a ∣ (a + 1) * (c + 1) * (a * c + a + c))
    (h2 : c ∣ (a + 1) * (c + 1) * (a * c + a + c)) : c = a * (a + 1) := by
  have e1 : (a + 1) * (c + 1) * (a * c + a + c) = a * ((c + 1) * (a * c + a + 2 * c + 1)) + c * (c + 1) := by
    ring
  have e2 : (a + 1) * (c + 1) * (a * c + a + c) = c * ((a + 1) * (a * c + c + 2 * a + 1)) + a * (a + 1) := by
    ring
  rw [e1] at h1
  rw [e2] at h2
  have h1' : a ∣ c * (c + 1) := (Nat.dvd_add_right (dvd_mul_right _ _)).mp h1
  have h2' : c ∣ a * (a + 1) := (Nat.dvd_add_right (dvd_mul_right _ _)).mp h2
  have cop : Nat.Coprime a (c + 1) := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hq]
    intro h
    have := Nat.le_of_dvd ha h
    omega
  have hac : a ∣ c := cop.dvd_of_dvd_mul_right h1'
  obtain ⟨m, rfl⟩ := hac
  have hm : m ∣ a + 1 := by
    rw [mul_dvd_mul_iff_left (by omega : a ≠ 0)] at h2'
    exact h2'
  rcases (Nat.dvd_prime hp).mp hm with h | h
  · subst h; omega
  · subst h; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a306270.main := by
  intro k p q hp hq hk h4 hin
  obtain ⟨-, -, hb⟩ := hin
  subst hk
  by_cases hpq : p = q
  · exfalso
    subst hpq
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      rcases Nat.lt_or_ge p 3 with h | h
      · interval_cases p; omega
      · exact h
    have hodd : Odd p := hp.odd_of_ne_two (by omega)
    haveI := Fact.mk hp
    have hc : Nat.Coprime (1 + p) (p * p) := by
      apply Nat.Coprime.mul_right <;>
      · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
        intro h
        have : p ∣ 1 := (Nat.dvd_add_left (dvd_refl p)).mp h
        exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    have h := hb (1 + p) hc
    set N := p * p * (p * p - 1) with hN
    have hpos : 1 ≤ (1 + p) ^ N := Nat.one_le_pow _ _ (by omega)
    have hdvd : (p * p) ^ 2 ∣ (1 + p) ^ N - 1 :=
      (Nat.modEq_iff_dvd' hpos).mp h.symm
    have hN0 : N ≠ 0 := by
      rw [hN]; apply Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega))
      have : 1 < p * p := by nlinarith
      omega
    have hv := padicValNat.pow_sub_pow (p := p) (x := 1 + p) (y := 1) hodd (by omega)
      (by simp) (by
        intro h
        have : p ∣ 1 := (Nat.dvd_add_left (dvd_refl p)).mp h
        exact hp.one_lt.ne' (Nat.dvd_one.mp this)) hN0
    rw [one_pow, show 1 + p - 1 = p by omega, padicValNat_self] at hv
    have hvN : padicValNat p N = 2 := by
      have hnd : ¬ p ∣ p * p - 1 := by
        intro h
        have h2 : p ∣ p * p := dvd_mul_right p p
        have : p ∣ p * p - (p * p - 1) := Nat.dvd_sub h2 h
        rw [show p * p - (p * p - 1) = 1 by
          have : 1 < p * p := by nlinarith
          omega] at this
        exact hp.one_lt.ne' (Nat.dvd_one.mp this)
      rw [hN, padicValNat.mul (by positivity) (by
          have : 1 < p * p := by nlinarith
          omega), padicValNat.mul (by omega) (by omega), padicValNat_self,
        padicValNat.eq_zero_of_not_dvd hnd]
    rw [hvN] at hv
    have hne : (1 + p) ^ N - 1 ≠ 0 := by
      have : 1 < (1 + p) ^ N := Nat.one_lt_pow hN0 (by omega)
      omega
    have h4' : p ^ 4 ∣ (1 + p) ^ N - 1 := by
      have : (p * p) ^ 2 = p ^ 4 := by ring
      rwa [this] at hdvd
    have := (padicValNat_dvd_iff_le hne).mp h4'
    omega
  · have d1 := modp p q _ hp hq hpq hb
    have d2 := modp q p _ hq hp (Ne.symm hpq) (by
      intro b hb'
      rw [mul_comm q p]
      exact hb b (by rwa [mul_comm] at hb'))
    obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, q = c + 1 := ⟨q - 1, by have := hq.two_le; omega⟩
    have ha : 0 < a := by have := hp.two_le; omega
    have hc : 0 < c := by have := hq.two_le; omega
    have ek : (a + 1) * (c + 1) * ((a + 1) * (c + 1) - 1) = (a + 1) * (c + 1) * (a * c + a + c) := by
      congr 1
      have : (a + 1) * (c + 1) = a * c + a + c + 1 := by ring
      omega
    rw [ek, show a + 1 - 1 = a by omega] at d1
    rw [ek, show c + 1 - 1 = c by omega] at d2
    rcases Nat.lt_or_gt_of_ne (show a ≠ c by intro h; exact hpq (by rw [h])) with hlt | hlt
    · have := final a c ha hlt hp hq d1 d2
      subst this
      refine ⟨a + 1, hp, ?_, ?_⟩
      · have : (a + 1) ^ 2 - (a + 1) + 1 = a * (a + 1) + 1 := by
          have : (a + 1) ^ 2 = a * (a + 1) + (a + 1) := by ring
          omega
        rw [this]; exact hq
      · have : (a + 1) ^ 2 - (a + 1) + 1 = a * (a + 1) + 1 := by
          have : (a + 1) ^ 2 = a * (a + 1) + (a + 1) := by ring
          omega
        rw [this]
    · have e' : (a + 1) * (c + 1) * (a * c + a + c) = (c + 1) * (a + 1) * (c * a + c + a) := by ring
      rw [e'] at d1 d2
      have := final c a hc hlt hq hp d2 d1
      subst this
      refine ⟨c + 1, hq, ?_, ?_⟩
      · have : (c + 1) ^ 2 - (c + 1) + 1 = c * (c + 1) + 1 := by
          have : (c + 1) ^ 2 = c * (c + 1) + (c + 1) := by ring
          omega
        rw [this]; exact hp
      · have : (c + 1) ^ 2 - (c + 1) + 1 = c * (c + 1) + 1 := by
          have : (c + 1) ^ 2 = c * (c + 1) + (c + 1) := by ring
          omega
        rw [this, mul_comm]
