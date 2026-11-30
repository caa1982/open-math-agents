import OMAStatements.S_mo_229321
import Mathlib

open OMA.S_mo_229321

open NumberField

namespace HV26mo229321

lemma part1 (q : ℕ) (a : ℤ) (α : ℂ) (hq : 0 < q) (ha : a ^ 2 ≤ 4 * (q : ℤ))
    (h : α ^ 2 - (a : ℂ) * α + (q : ℂ) = 0) :
    RootUnity (normalized q α) ↔ (q : ℤ) ∣ a ^ 2 := by
  set s : ℂ := ((Real.sqrt q : ℝ) : ℂ) with hs
  have hs2 : s ^ 2 = (q : ℂ) := by
    rw [hs, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    simp
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hs0 : s ≠ 0 := by
    intro h0; rw [h0] at hs2; simp at hs2; exact hq0 hs2.symm
  set u := normalized q α with hu
  have hu' : u = α / s := rfl
  set c : ℂ := (a : ℂ) / s with hc
  have hc2 : c ^ 2 = ((a : ℂ)) ^ 2 / q := by rw [hc, div_pow, hs2]
  have hequ : u ^ 2 - c * u + 1 = 0 := by
    rw [hu', hc]
    field_simp
    rw [hs2]
    linear_combination h
  have hα0 : α ≠ 0 := by
    intro h0; rw [h0] at h; simp at h; omega
  have hu0 : u ≠ 0 := by rw [hu']; exact div_ne_zero hα0 hs0
  constructor
  · rintro ⟨d, hd, hud⟩
    have hint : IsIntegral ℤ u := IsIntegral.of_pow hd (by rw [hud]; exact isIntegral_one)
    have hinv : u⁻¹ = u ^ (d - 1) := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hu0, ← pow_succ, Nat.sub_add_cancel hd, hud]
    have hcu : c = u + u⁻¹ := by
      field_simp
      linear_combination -hequ
    have hcint : IsIntegral ℤ (c ^ 2) := by
      rw [hcu, hinv]
      exact (hint.add (hint.pow _)).pow 2
    have hr : c ^ 2 = algebraMap ℚ ℂ ((a : ℚ) ^ 2 / q) := by
      rw [hc2]; push_cast; rfl
    rw [hr] at hcint
    have hrint : IsIntegral ℤ ((a : ℚ) ^ 2 / q) :=
      (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp hcint
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrint
    refine ⟨m, ?_⟩
    have hq0' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    have : ((a ^ 2 : ℤ) : ℚ) = ((q * m : ℤ) : ℚ) := by
      push_cast
      simp only [algebraMap_int_eq, eq_intCast] at hm
      rw [hm]
      field_simp
    exact_mod_cast this
  · rintro ⟨k, hk⟩
    have hk0 : 0 ≤ k := by
      by_contra hneg
      replace hneg := not_le.mp hneg
      have : (q : ℤ) * k < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hq) hneg
      nlinarith [sq_nonneg a]
    have hk4 : k ≤ 4 := by
      by_contra hbig
      replace hbig := not_le.mp hbig
      have : (q : ℤ) * 4 < (q : ℤ) * k := by
        apply mul_lt_mul_of_pos_left hbig; exact_mod_cast hq
      linarith
    have hck : c ^ 2 = (k : ℂ) := by
      rw [hc2]
      have : ((a : ℂ)) ^ 2 = (q : ℂ) * k := by exact_mod_cast hk
      rw [this]
      field_simp
    have hw : (u ^ 2) ^ 2 - ((k : ℂ) - 2) * u ^ 2 + 1 = 0 := by
      rw [← hck]
      linear_combination (u ^ 2 + c * u + 1) * hequ
    refine ⟨24, by norm_num, ?_⟩
    have h12 : (u ^ 2) ^ 12 = 1 := by
      set w := u ^ 2
      interval_cases k
      · have hw' : (w + 1) ^ 2 = 0 := by push_cast at hw; linear_combination hw
        have : w = -1 := by linear_combination pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hw'
        rw [this]; norm_num
      · push_cast at hw
        linear_combination (w - 1) * (w ^ 9 + w ^ 6 + w ^ 3 + 1) * hw
      · push_cast at hw
        linear_combination (w ^ 10 - w ^ 8 + w ^ 6 - w ^ 4 + w ^ 2 - 1) * hw
      · push_cast at hw
        linear_combination (w + 1) * (w ^ 3 - 1) * (w ^ 6 + 1) * hw
      · have hw' : (w - 1) ^ 2 = 0 := by push_cast at hw; linear_combination hw
        have : w = 1 := by linear_combination pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hw'
        rw [this]; norm_num
    rw [show 24 = 2 * 12 by norm_num, pow_mul, h12]

lemma part2 (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (π γ : 𝓞 K) (h2 : Module.finrank ℚ K = 2) (h : Ideal.span {π} = Ideal.span {γ}) :
    ∃ u : (𝓞 K)ˣ, IsOfFinOrder u ∧ π * (u : 𝓞 K) = γ := by
  have hrank : Units.rank K = 0 := by
    have e1 := InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
    have e2 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := K)
    have e3 := IsTotallyComplex.nrRealPlaces_eq_zero (K := K)
    unfold Units.rank
    omega
  obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.mp h)
  refine ⟨u, ?_, hu⟩
  obtain ⟨⟨ζ, e⟩, hζ, _⟩ := Units.exist_unique_eq_mul_prod K u
  have hp : ∏ i, (Units.fundSystem K i) ^ (e i) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    exact absurd i.isLt (by omega)
  simp only at hζ
  rw [hp, mul_one] at hζ
  rw [hζ]
  exact ζ.2

lemma points : pointsFive = 8 := by
  have h : ∀ P : ZMod 5 × ZMod 5, curveFive.toAffine.Equation P.1 P.2 ↔ P.2 ^ 2 = P.1 ^ 3 - P.1 := by
    intro P
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [curveFive]
    constructor <;> intro h <;> linear_combination h
  unfold pointsFive
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card]
  decide

end HV26mo229321

open HV26mo229321 in
theorem OMA.solution : type_of% @OMA.S_mo_229321.main := by
  refine ⟨fun q a α hq ha h => part1 q a α hq ha h, fun K _ _ _ π γ h2 h => part2 K π γ h2 h, ?_⟩
  have ht : traceFive = -2 := by unfold traceFive; rw [points]; norm_num
  refine ⟨points, ht, fun α hα => ?_⟩
  have := part1 5 (-2) α (by norm_num) (by norm_num) (by rw [ht] at hα; push_cast at hα ⊢; linear_combination hα)
  rw [this]
  decide
