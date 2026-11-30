import OMAStatements.S_mo_298698
import Mathlib

open OMA.S_mo_298698
open Polynomial

theorem hv_z2 : ∀ z : ZMod 2, z^2 - z + 1 ≠ 0 := by decide

theorem hv_z3 : ∀ b : ZMod 3, b^2 = 0 ∨ b^2 = 1 := by decide

theorem hv_root (m p : ℕ) [Fact p.Prime] :
    (∃ a : ZMod p, (rareRoot m (ZMod p)).IsRoot a ∧ (X * rareRoot m (ZMod p)).IsRoot a) ↔
      2^(m+2)*3 ∣ p-1 := by
  have hp := (Fact.out : p.Prime)
  have hroot : ∀ a : ZMod p, (rareRoot m (ZMod p)).IsRoot a ↔
      (a^(2^(m+1)))^2 - a^(2^(m+1)) + 1 = 0 := by
    intro a
    simp only [IsRoot, rareRoot, eval_add, eval_sub, eval_pow, eval_X, eval_one]
    rw [← pow_mul, mul_comm (2^(m+1)) 2]
  constructor
  · rintro ⟨a, ha, -⟩
    rw [hroot] at ha
    have hy3 : (a^(2^(m+1)))^3 = -1 := by linear_combination (a^(2^(m+1)) + 1) * ha
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hv_z2 _ ha
    have hp3 : p ≠ 3 := by
      rintro rfl
      have h2 := hv_z3 a
      have hyN : a^(2^(m+1)) = (a^2)^(2^m) := by rw [← pow_mul, pow_succ, mul_comm]
      rw [hyN] at ha
      rcases h2 with h2 | h2 <;> rw [h2] at ha <;> simp at ha
    have hm1 : (-1 : ZMod p) ≠ 1 := by
      intro h
      have : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -h
      rw [ZMod.natCast_eq_zero_iff] at this
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
    have hy2 : (a^(2^(m+1)))^2 ≠ 1 := by
      intro h
      have h3 : ((3 : ℕ) : ZMod p) = 0 := by
        push_cast; linear_combination (a^(2^(m+1)) + 2) * ha + (-a^(2^(m+1)) - 1) * h
      rw [ZMod.natCast_eq_zero_iff] at h3
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h3)
    have hy0 : a^(2^(m+1)) ≠ 0 := by intro h; rw [h] at ha; simp at ha
    have ha0 : a ≠ 0 := fun h => hy0 (by rw [h]; exact zero_pow (by positivity))
    have h3 : 3 ∣ p - 1 := by
      have ho : orderOf ((a^(2^(m+1)))^2) = 3 := by
        apply orderOf_eq_prime
        · rw [← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hy3]; norm_num
        · exact hy2
      rw [← ho]
      exact ZMod.orderOf_dvd_card_sub_one (pow_ne_zero 2 hy0)
    have h2 : 2^(m+2) ∣ p - 1 := by
      have e1 : (a^3)^(2^(m+1)) = (a^(2^(m+1)))^3 := by ring
      have e2 : (a^3)^(2^(m+1+1)) = ((a^(2^(m+1)))^3)^2 := by ring
      have ho : orderOf (a^3) = 2^(m+1+1) := by
        apply orderOf_eq_prime_pow
        · rw [e1, hy3]; exact hm1
        · rw [e2, hy3]; norm_num
      rw [← ho]
      exact ZMod.orderOf_dvd_card_sub_one (pow_ne_zero _ ha0)
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow_left _ (by norm_num)) h2 h3
  · intro hK
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
    rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
    have hK' : 2^(m+2)*3 ∣ orderOf g := hg ▸ hK
    have hu := orderOf_pow_orderOf_div (orderOf_pos g).ne' hK'
    set u := g ^ (orderOf g / (2^(m+2)*3))
    set a : ZMod p := (u : ZMod p)
    have hoa : orderOf a = 2^(m+2)*3 := by rw [orderOf_units]; exact hu
    have hN2 : 2^(m+2) = 2^(m+1) * 2 := by rw [pow_succ]
    have hNp : 0 < 2^(m+1) := by positivity
    have hr : (rareRoot m (ZMod p)).IsRoot a := by
      rw [hroot]
      set y := a^(2^(m+1)) with hy
      have h6 : y^6 = 1 := by
        rw [hy, ← pow_mul, show 2^(m+1) * 6 = 2^(m+2)*3 by rw [hN2]; ring, ← hoa,
          pow_orderOf_eq_one]
      have h3 : y^3 ≠ 1 := by
        rw [hy, ← pow_mul]
        exact pow_ne_one_of_lt_orderOf (by positivity) (by rw [hoa, hN2]; omega)
      have h2 : y^2 ≠ 1 := by
        rw [hy, ← pow_mul]
        exact pow_ne_one_of_lt_orderOf (by positivity) (by rw [hoa, hN2]; omega)
      have hy3 : y^3 = -1 := by
        have : (y^3 - 1) * (y^3 + 1) = 0 := by linear_combination h6
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (sub_eq_zero.1 h) h3
        · linear_combination h
      have hy1 : y + 1 ≠ 0 := by
        intro h; apply h2; rw [show y = -1 by linear_combination h]; norm_num
      have : (y + 1) * (y^2 - y + 1) = 0 := by linear_combination hy3
      exact (mul_eq_zero.1 this).resolve_left hy1
    exact ⟨a, hr, by rw [IsRoot, eval_mul, hr.eq_zero, mul_zero]⟩

theorem OMA.solution : type_of% @OMA.S_mo_298698.main := by
  refine ⟨fun m => ⟨⟨rareRoot m ℚ, ?_, dvd_rfl, dvd_mul_left _ _⟩, fun p hp => ?_⟩, fun D => ⟨?_, ?_⟩⟩
  · by_contra h0
    push Not at h0
    have hc := eq_C_of_natDegree_eq_zero (Nat.le_zero.1 h0)
    have e0 := congrArg (eval (0:ℚ)) hc
    have e2 := congrArg (eval (2:ℚ)) hc
    simp only [rareRoot, eval_add, eval_sub, eval_pow, eval_X, eval_one, eval_C] at e0 e2
    rw [← e0, zero_pow (by positivity), zero_pow (by positivity)] at e2
    have h1 : (1:ℚ) < 2^(2^(m+1)) := one_lt_pow₀ (by norm_num) (by positivity)
    have : (2:ℚ)^(2 * 2^(m+1)) = (2^(2^(m+1)))^2 := by rw [mul_comm, pow_mul]
    nlinarith
  · have := Fact.mk hp
    exact hv_root m p
  · obtain ⟨s, hs⟩ := sub_dvd_pow_sub_pow (X : ℚ[X]) (C 2) D
    have hc : C ((2:ℚ)^D)⁻¹ * (C 2)^D = 1 := by
      rw [← map_pow, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
    refine ⟨-(C ((2:ℚ)^D)⁻¹) * (1 + s), C ((2:ℚ)^D)⁻¹, ?_⟩
    unfold longLift
    linear_combination (C ((2:ℚ)^D)⁻¹) * hs + hc
  · intro k
    constructor
    · rintro ⟨a, ha, he⟩
      have ha2 : a = 2 := sub_eq_zero.1 ha
      subst ha2
      simp only [longLift, eval_add, eval_sub, eval_pow, eval_X, eval_C, add_sub_cancel_right]
        at he
      have : ((2^D : ℕ) : ZMod (2^k)) = 0 := by push_cast; exact he
      rw [ZMod.natCast_eq_zero_iff] at this
      exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 this
    · intro hk
      refine ⟨2, sub_self _, ?_⟩
      simp only [longLift, eval_add, eval_sub, eval_pow, eval_X, eval_C, add_sub_cancel_right]
      have : ((2^D : ℕ) : ZMod (2^k)) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]; exact Nat.pow_dvd_pow 2 hk
      push_cast at this
      exact this
