import OMAStatements.S_mo_214771
import Mathlib

open OMA.S_mo_214771

theorem OMA.solution : type_of% @OMA.S_mo_214771.main := by
  intro n
  dsimp only
  have e : (Finset.Icc 1 n).product (Finset.Icc 1 n) = Finset.Icc 1 n ×ˢ Finset.Icc 1 n := rfl
  rw [e]
  have hsub : (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).image (fun ab => Nat.lcm ab.1 ab.2) ⊆
      (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).image (fun ab => ab.1 * ab.2) := by
    intro m hm
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc] at hm ⊢
    obtain ⟨⟨a, b⟩, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, rfl⟩ := hm
    refine ⟨⟨a / Nat.gcd a b, b⟩, ⟨⟨?_, ?_⟩, hb1, hb2⟩, ?_⟩
    · exact Nat.div_pos (Nat.gcd_le_left b ha1) (Nat.gcd_pos_of_pos_left b ha1)
    · exact le_trans (Nat.div_le_self _ _) ha2
    · exact Nat.div_mul_right_comm (Nat.gcd_dvd_left a b) b
  refine ⟨Finset.card_le_card hsub, fun hn => Finset.card_lt_card ?_⟩
  rw [Finset.ssubset_iff_of_subset hsub]
  refine ⟨n * n, ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨n, n⟩, ⟨⟨by omega, le_rfl⟩, ⟨by omega, le_rfl⟩⟩, rfl⟩
  · simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, not_exists, not_and]
    rintro ⟨a, b⟩ ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ hab
    have hg := Nat.gcd_mul_lcm a b
    simp only at hab
    rw [hab] at hg
    have hg1 : 1 ≤ Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha1
    have hab2 : a * b ≤ n * n := Nat.mul_le_mul ha2 hb2
    have hg2 : Nat.gcd a b = 1 := by nlinarith
    have hn2 : a * b = n * n := by rw [hg2] at hg; omega
    have han : a = n := by
      by_contra h
      have : a < n := lt_of_le_of_ne ha2 h
      nlinarith
    have hbn : b = n := by
      subst han
      by_contra h
      have : b < a := lt_of_le_of_ne hb2 h
      nlinarith
    subst han; subst hbn
    rw [Nat.gcd_self] at hg2
    omega
