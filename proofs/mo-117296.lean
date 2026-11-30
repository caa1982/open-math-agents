import OMAStatements.S_mo_117296
import Mathlib

open OMA.S_mo_117296

theorem OMA.solution : type_of% @OMA.S_mo_117296.main := by
  intro p l hp hl
  haveI := Fact.mk hl
  constructor
  · rintro ⟨n, hn⟩
    have h0 : ((∑ i ∈ Finset.range p, n ^ i : ℤ) : ZMod l) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hn
    push_cast at h0
    set x : ZMod l := (n : ZMod l)
    have hxp : x ^ p = 1 := by
      have := geom_sum_mul x p
      rw [h0, zero_mul] at this
      exact (sub_eq_zero.mp this.symm)
    by_cases hx1 : x = 1
    · left
      rw [hx1] at h0
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0
      have hd : l ∣ p := (ZMod.natCast_eq_zero_iff p l).mp h0
      exact ((Nat.prime_dvd_prime_iff_eq hl hp).mp hd)
    · right
      have hx0 : x ≠ 0 := by
        intro h
        rw [h, zero_pow hp.ne_zero] at hxp
        exact zero_ne_one hxp
      have hord : orderOf x = p := by
        have hdv : orderOf x ∣ p := orderOf_dvd_of_pow_eq_one hxp
        rcases (Nat.dvd_prime hp).mp hdv with h | h
        · exact absurd (orderOf_eq_one_iff.mp h) hx1
        · exact h
      have hdl : p ∣ l - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hx0
      exact ((Nat.modEq_iff_dvd' hl.one_le).mpr hdl).symm
  · rintro (rfl | hmod)
    · refine ⟨1, ?_⟩
      simp
    · have hdl : p ∣ l - 1 := (Nat.modEq_iff_dvd' hl.one_le).mp hmod.symm
      have hcard : p ∣ Fintype.card (ZMod l)ˣ := by rw [ZMod.card_units l]; exact hdl
      haveI := Fact.mk hp
      obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card p hcard
      set y : ZMod l := (u : ZMod l)
      have hyp : y ^ p = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
      have hy1 : y ≠ 1 := by
        intro h
        have : u = 1 := Units.ext h
        rw [this, orderOf_one] at hu
        exact hp.one_lt.ne hu
      have hS : (∑ i ∈ Finset.range p, y ^ i) = 0 := by
        have := geom_sum_mul y p
        rw [hyp, sub_self] at this
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exact absurd (sub_eq_zero.mp h) hy1
      refine ⟨(y.val : ℤ), ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simpa [y] using hS
