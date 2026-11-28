import OMAStatements.S_mo_453695
import Mathlib

open OMA.S_mo_453695
open PowerSeries

theorem cat_eq : catalanInt ^ 2 * X + 1 = catalanInt := by
  have := congrArg (PowerSeries.map (Nat.castRingHom ℤ)) PowerSeries.catalanSeries_sq_mul_X_add_one
  simpa [catalanInt, map_add, map_mul, map_pow, map_X] using this

theorem cat_coeff (k : ℕ) : coeff k catalanInt = (catalan k : ℤ) := by
  simp [catalanInt, PowerSeries.catalanSeries_coeff]

theorem hy : HasSubst (X * catalanInt : PowerSeries ℤ) :=
  HasSubst.of_constantCoeff_zero' (by simp)

theorem subst_B (j : ℕ) :
    subst (X * catalanInt) (mk fun n => (Nat.choose (j + n) j : ℤ)) = catalanInt ^ (j + 1) := by
  set y : PowerSeries ℤ := X * catalanInt
  set B : PowerSeries ℤ := mk fun n => (Nat.choose (j + n) j : ℤ)
  have h1 : B * (1 - X) ^ (j + 1) = 1 := mk_add_choose_mul_one_sub_pow_eq_one ℤ j
  have h2 : subst y B * (1 - y) ^ (j + 1) = 1 := by
    have := congrArg (substAlgHom (R := ℤ) hy) h1
    rw [map_mul, map_pow, map_sub, map_one] at this
    simp only [coe_substAlgHom] at this
    rw [subst_X hy] at this
    exact this
  have h3 : catalanInt * (1 - y) = 1 := by
    have e : catalanInt * (1 - y) = catalanInt - catalanInt ^ 2 * X := by simp only [y]; ring
    rw [e]
    linear_combination (-1 : PowerSeries ℤ) * cat_eq
  calc subst y B = subst y B * (catalanInt * (1 - y)) ^ (j + 1) := by rw [h3, one_pow, mul_one]
    _ = catalanInt ^ (j + 1) * (subst y B * (1 - y) ^ (j + 1)) := by rw [mul_pow]; ring
    _ = catalanInt ^ (j + 1) := by rw [h2, mul_one]

theorem iden (j n : ℕ) : coeff (n + 1) (catalanInt ^ (j + 1)) =
    ∑ p ∈ Finset.range (n + 1), ((j + p + 1).choose (p + 1) : ℤ) * coeff (n - p) (catalanInt ^ (p + 1)) := by
  rw [← subst_B j, coeff_subst' hy]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 2))]
  · rw [Finset.sum_range_succ']
    simp only [coeff_mk, pow_zero, coeff_one, Nat.add_one_ne_zero, if_false, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_range] at hp
    rw [mul_pow, coeff_X_pow_mul', if_pos (by omega), smul_eq_mul,
      show n + 1 - (p + 1) = n - p by omega]
    congr 2
    have hc : (j + (p + 1)).choose j = (j + p + 1).choose (p + 1) := Nat.choose_symm_add
    exact_mod_cast hc
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hcon
    apply hd
    rw [mul_pow, coeff_X_pow_mul', if_neg (by omega), smul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_453695.main := by
  intro L ⟨hdiag, hrec⟩
  have part1 : ∀ n j : ℕ, (L (n+j) j : ℤ) = PowerSeries.coeff n (catalanInt^(j+1)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j
      rcases n with _ | n
      · have hc0 : constantCoeff catalanInt = 1 := by
          rw [← coeff_zero_eq_constantCoeff_apply, cat_coeff]; simp
        simp [hdiag, hc0]
      · rw [show n + 1 + j = n + j + 1 by ring, hrec, iden]
        push_cast
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_range] at hp
        congr 1
        have := ih (n - p) (by omega) p
        rw [show n - p + p = n by omega] at this
        exact this
  refine ⟨part1, ?_⟩
  intro n
  have h := iden 0 n
  simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_one, cat_coeff] at h
  have : (∑ j ∈ Finset.range (n + 1), L n j : ℤ) = catalan (n + 1) := by
    rw [h]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_range] at hp
    have := part1 (n - p) p
    rw [show n - p + p = n by omega] at this
    rw [this]
  exact_mod_cast this
