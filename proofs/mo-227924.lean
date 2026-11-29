import OMAStatements.S_mo_227924
import Mathlib

open OMA.S_mo_227924

/- Counterexample: c a large prime, m = n = 0, A = all units (symmetric around K = 1, a unit);
then the sum is |A| = c - 1, which is not O(c^(1/2)). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227924.main) := by
  rintro ⟨C, hC⟩
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (Nat.ceil ((|C| + 3) ^ 2) + 3)
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by omega
  have hcard : ((Finset.univ : Finset (ZMod p)ˣ).card : ℝ) = (p : ℝ) - 1 := by
    rw [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have : 1 ≤ p := by omega
    push_cast [this]
    ring
  have hKl : Kl p 0 0 Finset.univ = ((Finset.univ : Finset (ZMod p)ˣ).card : ℂ) := by
    unfold Kl
    have h1 : ∀ q : (ZMod p)ˣ,
        e p ((q : ZMod p) * ((0 : ℤ) : ZMod p) + ((0 : ℤ) : ZMod p) * ((q⁻¹ : (ZMod p)ˣ) : ZMod p)) = 1 := by
      intro q
      rw [Int.cast_zero, mul_zero, zero_mul, add_zero]
      unfold e
      rw [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero]
    rw [Finset.sum_congr rfl (fun q _ => h1 q), Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hs0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hss : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by positivity)
  have hsym : ∃ K : ZMod p, ∀ q ∈ (Finset.univ : Finset (ZMod p)ˣ),
      IsUnit (K - (q : ZMod p)) → ∃ r ∈ (Finset.univ : Finset (ZMod p)ˣ), (r : ZMod p) = K - q :=
    ⟨1, fun q _ hu => ⟨hu.unit, Finset.mem_univ _, hu.unit_spec⟩⟩
  have hsize : Real.sqrt p ≤ ((Finset.univ : Finset (ZMod p)ˣ).card : ℝ) := by
    rw [hcard]
    nlinarith
  have h := hC p (by omega) 0 0 Finset.univ hsym hsize
  rw [hKl, Complex.norm_natCast, hcard] at h
  have hbig : (|C| + 3) ^ 2 ≤ (p : ℝ) := by
    have h1 := Nat.le_ceil ((|C| + 3) ^ 2)
    have h2 : ((Nat.ceil ((|C| + 3) ^ 2) : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : Nat.ceil ((|C| + 3) ^ 2) ≤ p)
    linarith
  have hs : |C| + 3 ≤ Real.sqrt p := by
    rw [Real.le_sqrt (by positivity) (by positivity)]; exact hbig
  have hCa : C ≤ |C| := le_abs_self C
  have hCa0 : 0 ≤ |C| := abs_nonneg C
  nlinarith
