import OMAStatements.S_oeis_a306746
import Mathlib

open OMA.S_oeis_a306746

namespace HV19a306746

/-- No two-element Goldbug set exists: with `p < q = max P`, the prime factors of `2m - p`
are all `q`, so `2m - p` is a power of `q` strictly between `q` and `4q`, forcing `q < 4`. -/
lemma core (m p q : ℕ) (hpq : p < q) (hp : p.Prime) (hq : q.Prime) (hp2 : ¬ p ∣ 2 * m)
    (hq2 : ¬ q ∣ 2 * m) (hsub : ∀ r, r.Prime → r ∣ 2 * m - p → r = p ∨ r = q)
    (hlo : m < 2 * q) (hhi : q < m) : False := by
  have hpN : ¬ p ∣ 2 * m - p := by
    intro h
    apply hp2
    have : 2 * m = (2 * m - p) + p := by omega
    rw [this]
    exact dvd_add h dvd_rfl
  have hN0 : 2 * m - p ≠ 0 := by omega
  have huniq : ∀ {d : ℕ}, Nat.Prime d → d ∣ 2 * m - p → d = q := by
    intro d hd hdN
    rcases hsub d hd hdN with h | h
    · subst h; exact absurd hdN hpN
    · exact h
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hN0 huniq
  set k := (2 * m - p).primeFactorsList.length
  have hq2' : 2 ≤ q := hq.two_le
  have hgt : q < 2 * m - p := by omega
  have hlt : 2 * m - p < 4 * q := by omega
  have hk2 : 2 ≤ k := by
    by_contra hk
    push_neg at hk
    interval_cases k
    · rw [pow_zero] at hpow; omega
    · rw [pow_one] at hpow; omega
  have hsq : q ^ 2 ≤ 2 * m - p := by
    rw [hpow]; exact Nat.pow_le_pow_right (by omega) hk2
  have hq4 : q < 4 := by nlinarith
  interval_cases q
  · exact hq2 (dvd_mul_right 2 m)
  · interval_cases p
    · exact absurd hp Nat.not_prime_zero
    · exact absurd hp Nat.not_prime_one
    · exact hp2 (dvd_mul_right 2 m)

lemma pairCase (m p q : ℕ) (hpq : p < q) (hP : IsGoldbugSet m {p, q}) : False := by
  obtain ⟨hpr, hfac, hne, hlo, hhi⟩ := hP
  have hmax : ({p, q} : Finset ℕ).max' hne = q := by
    apply le_antisymm
    · apply Finset.max'_le
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> omega
    · exact Finset.le_max' _ q (by simp)
  rw [hmax] at hlo hhi
  obtain ⟨hp, hp2⟩ := hpr p (by simp)
  obtain ⟨hq, hq2⟩ := hpr q (by simp)
  have hprod : ∏ z ∈ ({p, q} : Finset ℕ), (2 * m - z) = (2 * m - p) * (2 * m - q) :=
    Finset.prod_pair (by omega)
  rw [hprod] at hfac
  refine core m p q hpq hp hq hp2 hq2 (fun r hr hrd => ?_) hlo hhi
  have hmem : r ∈ ((2 * m - p) * (2 * m - q)).primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨hr, dvd_mul_of_dvd_left hrd _, ?_⟩
    have h1 : 0 < 2 * m - p := by omega
    have h2 : 0 < 2 * m - q := by omega
    positivity
  have := hfac hmem
  simpa using this

lemma noPair (m : ℕ) (P : Finset ℕ) (hP : IsGoldbugSet m P) (hc : P.card = 2) : False := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
  rcases lt_or_gt_of_ne hxy with h | h
  · exact pairCase m x y h hP
  · rw [Finset.pair_comm] at hP
    exact pairCase m y x h hP

end HV19a306746

open HV19a306746 in
theorem OMA.solution : type_of% @OMA.S_oeis_a306746.main := by
  rintro m ⟨⟨P, hP, hc⟩, -⟩
  exact noPair m P hP hc
