import OMAStatements.S_oeis_a007949
import Mathlib

open OMA.S_oeis_a007949

namespace HV19a007949

lemma D {x n : ℕ} (hx : x ≠ 0) : 3 ^ n ∣ x ↔ n ≤ padicValNat 3 x :=
  padicValNat_dvd_iff_le_of_ne_one (by norm_num) hx

lemma vexact (c r : ℕ) (hr : ¬ 3 ∣ r) : padicValNat 3 (3 ^ c * r) = c := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hr0 : r ≠ 0 := by rintro rfl; exact hr (dvd_zero 3)
  rw [padicValNat.mul (by positivity) hr0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hr, add_zero]

lemma vshift (c A s : ℕ) (hA : 3 ^ c ∣ A) (hs : 0 < s) (hsc : s < 3 ^ c) :
    padicValNat 3 (A + s) = padicValNat 3 s := by
  set e := padicValNat 3 s with he
  have hs0 : s ≠ 0 := by omega
  have hes : 3 ^ e ∣ s := (D hs0).mpr le_rfl
  have hec : e < c := by
    by_contra hce
    push_neg at hce
    have : 3 ^ c ∣ s := (D hs0).mpr hce
    exact absurd (Nat.le_of_dvd hs this) (by omega)
  have hA1 : 3 ^ (e + 1) ∣ A := (Nat.pow_dvd_pow 3 (by omega)).trans hA
  have hAs0 : A + s ≠ 0 := by omega
  apply le_antisymm
  · by_contra hlt
    push_neg at hlt
    have h1 : 3 ^ (e + 1) ∣ A + s := (D hAs0).mpr hlt
    have h2 : 3 ^ (e + 1) ∣ s := (Nat.dvd_add_right hA1).mp h1
    have := (D hs0).mp h2
    omega
  · apply (D hAs0).mp
    exact dvd_add ((Nat.pow_dvd_pow 3 hec.le).trans hA) hes

lemma cubefree_a : Cubefree a := by
  intro i L hL h
  obtain ⟨j0, hj0, hmax⟩ := (Finset.range (3 * L)).exists_max_image
    (fun j => padicValNat 3 (i + j + 1)) ⟨0, by simp; omega⟩
  simp only [Finset.mem_range] at hj0 hmax
  set E := padicValNat 3 (i + j0 + 1) with hE
  set j := j0 % L with hjdef
  have hj : j < L := Nat.mod_lt _ hL
  have hq : j0 = j + L * (j0 / L) := by rw [hjdef]; exact (Nat.mod_add_div j0 L).symm
  have hq3 : j0 / L < 3 := by
    rw [Nat.div_lt_iff_lt_mul hL]; linarith
  obtain ⟨h1, h2⟩ := h j hj
  simp only [a] at h1 h2
  -- the three values agree, and one of them is E
  have hy : padicValNat 3 (i + j + 1) = E := by
    interval_cases hk : j0 / L
    · rw [hE, hq]; ring_nf
    · rw [h1, hE, hq]; ring_nf
    · rw [h2, hE, hq]; ring_nf
  have hyL : padicValNat 3 (i + L + j + 1) = E := by rw [← h1, hy]
  have hy2L : padicValNat 3 (i + 2 * L + j + 1) = E := by rw [← h2, hy]
  set y := i + j + 1 with hydef
  have ey1 : i + L + j + 1 = y + L := by omega
  have ey2 : i + 2 * L + j + 1 = y + 2 * L := by omega
  rw [ey1] at hyL
  rw [ey2] at hy2L
  have hy0 : y ≠ 0 := by omega
  have hyL0 : y + L ≠ 0 := by omega
  have hy2L0 : y + 2 * L ≠ 0 := by omega
  obtain ⟨u, hu⟩ : 3 ^ E ∣ y := (D hy0).mpr hy.ge
  obtain ⟨v, hv⟩ : 3 ^ E ∣ y + L := (D hyL0).mpr hyL.ge
  obtain ⟨w, hw⟩ : 3 ^ E ∣ y + 2 * L := (D hy2L0).mpr hy2L.ge
  have hP : 0 < 3 ^ E := by positivity
  have nu : ¬ 3 ∣ u := by
    rintro ⟨r, rfl⟩
    have : 3 ^ (E + 1) ∣ y := ⟨r, by rw [hu, pow_succ]; ring⟩
    have := (D hy0).mp this
    omega
  have nw : ¬ 3 ∣ w := by
    rintro ⟨r, rfl⟩
    have : 3 ^ (E + 1) ∣ y + 2 * L := ⟨r, by rw [hw, pow_succ]; ring⟩
    have := (D hy2L0).mp this
    omega
  have huv : u < v := by
    have : 3 ^ E * u < 3 ^ E * v := by rw [← hu, ← hv]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hsum : w + u = 2 * v := by
    have : 3 ^ E * (w + u) = 3 ^ E * (2 * v) := by
      rw [mul_add, ← hu, ← hw, mul_comm 2 v, ← mul_assoc, ← hv]; ring
    exact Nat.eq_of_mul_eq_mul_left hP this
  -- a multiple of 3 strictly between u and w
  obtain ⟨z, hz3, huz, hzw⟩ : ∃ z, 3 ∣ z ∧ u < z ∧ z < w := by
    have hu3 : u % 3 = 1 ∨ u % 3 = 2 := by omega
    have hw3 : w % 3 ≠ 0 := fun h => nw (Nat.dvd_of_mod_eq_zero h)
    rcases hu3 with h | h
    · exact ⟨u + 2, Nat.dvd_of_mod_eq_zero (by omega), by omega, by omega⟩
    · exact ⟨u + 1, Nat.dvd_of_mod_eq_zero (by omega), by omega, by omega⟩
  set X := 3 ^ E * z with hX
  have hyX : y < X := by rw [hu, hX]; exact Nat.mul_lt_mul_of_pos_left huz hP
  have hXw : X < y + 2 * L := by rw [hw, hX]; exact Nat.mul_lt_mul_of_pos_left hzw hP
  have hk : X - 1 - i < 3 * L := by omega
  have hidx : i + (X - 1 - i) + 1 = X := by omega
  have hle := hmax (X - 1 - i) hk
  rw [hidx] at hle
  have hX0 : X ≠ 0 := by omega
  have hdiv : 3 ^ (E + 1) ∣ X := by
    rw [hX, pow_succ]; exact mul_dvd_mul_left _ hz3
  have := (D hX0).mp hdiv
  omega

lemma greedy : ∀ f : ℕ → ℕ, Cubefree f → ∀ n : ℕ, (∀ j < n, f j = a j) → a n ≤ f n := by
  intro f hf n hag
  by_contra hlt
  push_neg at hlt
  set c := f n with hc
  simp only [a] at hlt
  have hn0 : n + 1 ≠ 0 := by omega
  obtain ⟨M, hM⟩ : 3 ^ (c + 1) ∣ n + 1 := (D hn0).mpr hlt
  have hM0 : M ≠ 0 := by rintro rfl; simp at hM
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  set L := 3 ^ c with hLdef
  have hL : 0 < L := by positivity
  have hn : n + 1 = 3 * L * M' + 3 * L := by rw [hM, pow_succ]; ring
  have hLi : L ∣ 3 * L * M' := ⟨3 * M', by ring⟩
  generalize hi : 3 * L * M' = i at hn hLi
  have hfv : ∀ p, p < n → f p = padicValNat 3 (p + 1) := fun p hp => by
    rw [hag p hp]; rfl
  have hvL : padicValNat 3 (i + L) = c := by
    rw [← hi, show 3 * L * M' + L = 3 ^ c * (3 * M' + 1) by rw [hLdef]; ring]
    exact vexact c _ (by omega)
  have hv2L : padicValNat 3 (i + 2 * L) = c := by
    rw [← hi, show 3 * L * M' + 2 * L = 3 ^ c * (3 * M' + 2) by rw [hLdef]; ring]
    exact vexact c _ (by omega)
  apply hf i L hL
  intro jj hjj
  by_cases hlast : jj + 1 < L
  · have e0 : f (i + jj) = padicValNat 3 (jj + 1) := by
      rw [hfv _ (by omega), show i + jj + 1 = i + (jj + 1) by omega]
      exact vshift c i (jj + 1) hLi (by omega) hlast
    have e1 : f (i + L + jj) = padicValNat 3 (jj + 1) := by
      rw [hfv _ (by omega), show i + L + jj + 1 = (i + L) + (jj + 1) by omega]
      exact vshift c (i + L) (jj + 1) (dvd_add hLi dvd_rfl) (by omega) hlast
    have e2 : f (i + 2 * L + jj) = padicValNat 3 (jj + 1) := by
      rw [hfv _ (by omega), show i + 2 * L + jj + 1 = (i + 2 * L) + (jj + 1) by omega]
      exact vshift c (i + 2 * L) (jj + 1) (dvd_add hLi (dvd_mul_left _ _)) (by omega) hlast
    rw [e0, e1, e2]
    exact ⟨rfl, rfl⟩
  · have e0 : f (i + jj) = c := by
      rw [hfv _ (by omega), show i + jj + 1 = i + L by omega, hvL]
    have e1 : f (i + L + jj) = c := by
      rw [hfv _ (by omega), show i + L + jj + 1 = i + 2 * L by omega, hv2L]
    have e2 : f (i + 2 * L + jj) = c := by
      rw [show i + 2 * L + jj = n by omega]
    rw [e0, e1, e2]
    exact ⟨rfl, rfl⟩

end HV19a007949

open HV19a007949 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007949.main :=
  ⟨cubefree_a, greedy⟩
