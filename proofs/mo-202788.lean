import OMAStatements.S_mo_202788
import Mathlib

open OMA.S_mo_202788

theorem OMA.solution : type_of% @OMA.S_mo_202788.main := by
  intro F _ _ q hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    have := (Fintype.one_lt_card (α := F))
    rw [hq] at this
    simp at this
  have hc : ringChar F = 2 := by
    rw [FiniteField.even_card_iff_char_two, hq]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
    simp [pow_succ]
  haveI : CharP F 2 := ringChar.of_eq hc
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : ∀ x : F, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  have hsq : ∀ x y : F, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => add_pow_char x y 2
  have h4 : ∀ x y : F, (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
    intro x y
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, pow_mul, hsq, hsq]
  have hadd : ∀ x y : F, (x + y) ^ 4 + (x + y) ^ 2 + (x + y)
      = (x ^ 4 + x ^ 2 + x) + (y ^ 4 + y ^ 2 + y) := by
    intro x y
    rw [h4, hsq]
    ring
  refine ⟨hadd, ?_⟩
  intro h3
  have hker : ∀ x : F, x ^ 4 + x ^ 2 + x = 0 → x = 0 := by
    intro x hx
    by_contra hx0
    have hx3 : x ^ 3 + x + 1 = 0 := by
      have : x * (x ^ 3 + x + 1) = 0 := by linear_combination hx
      exact (mul_eq_zero.mp this).resolve_left hx0
    have h7 : x ^ 7 = 1 := by
      linear_combination (x ^ 4 + x ^ 2 + x + 1) * hx3 - h2 (x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1)
    have hq1 : x ^ (2 ^ q - 1) = 1 := by
      rw [← hq]
      exact FiniteField.pow_card_sub_one_eq_one x hx0
    have ho7 : orderOf x ∣ 7 := orderOf_dvd_of_pow_eq_one h7
    have hoq : orderOf x ∣ 2 ^ q - 1 := orderOf_dvd_of_pow_eq_one hq1
    have hn7 : ¬ 7 ∣ 2 ^ q - 1 := by
      intro h
      apply h3
      have hpos : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      have hm : 2 ^ q % 7 = 1 := by omega
      have hr : 2 ^ q % 7 = 2 ^ (q % 3) % 7 := by
        conv_lhs => rw [← Nat.div_add_mod q 3]
        rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
        norm_num
      have hlt : q % 3 < 3 := Nat.mod_lt _ (by norm_num)
      rw [hr] at hm
      have : q % 3 = 0 := by
        interval_cases h : q % 3 <;> simp_all
      omega
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp ho7 with h1 | h1
    · rw [orderOf_eq_one_iff] at h1
      subst h1
      have : (1 : F) + 1 + 1 = 0 := by simpa using hx3
      rw [h2] at this
      simp at this
    · rw [h1] at hoq
      exact hn7 hoq
  apply Finite.injective_iff_bijective.mp
  intro a b hab
  have hab' : (a + b) ^ 4 + (a + b) ^ 2 + (a + b) = 0 := by
    rw [hadd]
    simp only at hab
    rw [hab, h2]
  have := hker _ hab'
  linear_combination this - h2 b
