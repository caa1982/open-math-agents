import OMAStatements.S_oeis_a003989
import Mathlib

open OMA.S_oeis_a003989

theorem OMA.solution : type_of% @OMA.S_oeis_a003989.main := by
  intro m n hm hn
  have hm0 : NeZero m := ⟨by omega⟩
  let s : AddSubgroup (ZMod m) := AddSubgroup.zmultiples (n : ZMod m)
  have hrel : ∀ a b : ZMod m,
      (Equiv.Perm.SameCycle.setoid (Equiv.addRight (n : ZMod m))) a b ↔
        (QuotientAddGroup.leftRel s) a b := by
    intro a b
    rw [QuotientAddGroup.leftRel_apply]
    change (∃ i : ℤ, ((Equiv.addRight (n : ZMod m)) ^ i) a = b) ↔ _
    simp only [Equiv.zsmul_addRight, Equiv.coe_addRight, s, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i, by rw [← hi]; abel⟩
    · rintro ⟨i, hi⟩; exact ⟨i, by rw [hi]; abel⟩
  have e : Quotient (Equiv.Perm.SameCycle.setoid (Equiv.addRight (n : ZMod m))) ≃ ZMod m ⧸ s :=
    Quotient.congr (Equiv.refl _) hrel
  rw [Nat.card_congr e]
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup s
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ (by omega), Nat.card_zmod] at h1
  have hd : 0 < m / m.gcd n := Nat.div_pos (Nat.gcd_le_left _ (by omega)) (Nat.gcd_pos_of_pos_left _ (by omega))
  have h2 : m = m.gcd n * (m / m.gcd n) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).symm
  have := h2.symm.trans h1
  exact (Nat.eq_of_mul_eq_mul_right hd this).symm
