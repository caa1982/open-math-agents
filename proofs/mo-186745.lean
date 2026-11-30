import OMAStatements.S_mo_186745
import Mathlib

open OMA.S_mo_186745

open Matrix
open scoped MatrixGroups

namespace OMA.S_mo_186745

/-- Hermite normal forms of determinant `m`: a divisor `d` (the lower right entry) and `b < d`. -/
abbrev HNF (m : ℕ) := Σ d : m.divisors, Fin d.val

theorem hv_cm (a b : SL(2, ℤ)) : ((a * b : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
    (a : Matrix (Fin 2) (Fin 2) ℤ) * (b : Matrix (Fin 2) (Fin 2) ℤ) := rfl

theorem hv_c1 : ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := rfl

theorem hv_cd (a : SL(2, ℤ)) : (a : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := a.2

def hnfMat (m : ℕ) (x : HNF m) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![((m / x.1.val : ℕ) : ℤ), (x.2.val : ℤ); 0, (x.1.val : ℤ)]

theorem hv_hnf_det (m : ℕ) (x : HNF m) : (hnfMat m x).det = m := by
  rw [hnfMat, det_fin_two_of, mul_zero, sub_zero]
  have := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors x.1.2)
  exact_mod_cast this

def hvE (m : ℕ) (p : SL(2, ℤ) × HNF m) : M2 m :=
  ⟨(p.1 : Matrix (Fin 2) (Fin 2) ℤ) * hnfMat m p.2, by
    rw [det_mul, hv_hnf_det, hv_cd, one_mul]⟩

theorem hv_hnf_pos (m : ℕ) (hm : 0 < m) (x : HNF m) :
    0 < ((m / x.1.val : ℕ) : ℤ) ∧ 0 < (x.1.val : ℤ) := by
  have hd := Nat.dvd_of_mem_divisors x.1.2
  have hdpos : 0 < x.1.val := Nat.pos_of_mem_divisors x.1.2
  constructor
  · exact_mod_cast Nat.div_pos (Nat.le_of_dvd hm hd) hdpos
  · exact_mod_cast hdpos

theorem hv_uniq (m : ℕ) (hm : 0 < m) (g : SL(2, ℤ)) (x y : HNF m)
    (h : (g : Matrix (Fin 2) (Fin 2) ℤ) * hnfMat m x = hnfMat m y) : g = 1 ∧ x = y := by
  obtain ⟨⟨d1, hd1⟩, b1⟩ := x
  obtain ⟨⟨d2, hd2⟩, b2⟩ := y
  have hp1 := hv_hnf_pos m hm ⟨⟨d1, hd1⟩, b1⟩
  have hp2 := hv_hnf_pos m hm ⟨⟨d2, hd2⟩, b2⟩
  simp only at hp1 hp2
  have hdet := g.2
  rw [det_fin_two] at hdet
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  have e11 := congrFun (congrFun h 1) 1
  simp only [hnfMat, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, empty_val', cons_val_fin_one, head_cons, mul_zero, add_zero, zero_add] at e00 e01 e10 e11
  set p := (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set q := (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  set r := (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set s := (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  have hr : r = 0 := by
    rcases mul_eq_zero.1 e10 with h' | h'
    · exact h'
    · exact absurd h' (ne_of_gt hp1.1)
  rw [hr, zero_mul, zero_add] at e11
  rw [hr, mul_zero, sub_zero] at hdet
  have hp : 0 < p := by
    by_contra hneg
    rw [not_lt] at hneg
    nlinarith
  have hp1' : p = 1 := by
    have := Int.eq_one_of_mul_eq_one_right hp.le hdet
    exact this
  rw [hp1', one_mul] at hdet
  rw [hdet, one_mul] at e11
  rw [hp1', one_mul] at e01
  have hb1 : (b1.val : ℤ) < d1 := by exact_mod_cast b1.2
  have hb2 : (b2.val : ℤ) < d2 := by exact_mod_cast b2.2
  have hb1' : (0 : ℤ) ≤ b1.val := by positivity
  have hb2' : (0 : ℤ) ≤ b2.val := by positivity
  have hq : q = 0 := by
    rw [← e11] at hb2
    by_contra hq0
    rcases lt_or_gt_of_ne hq0 with hq0 | hq0
    · have : q * (d1 : ℤ) ≤ -(d1 : ℤ) := by nlinarith
      linarith
    · have : (d1 : ℤ) ≤ q * (d1 : ℤ) := by nlinarith
      linarith
  rw [hq, zero_mul, add_zero] at e01
  have hdd : d1 = d2 := by exact_mod_cast e11
  subst hdd
  have hbb : b1 = b2 := Fin.ext (by exact_mod_cast e01)
  subst hbb
  refine ⟨?_, rfl⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [p, q, r, s, hp1', hq, hr, hdet] at * <;> assumption

theorem hv_inj (m : ℕ) (hm : 0 < m) : Function.Injective (hvE m) := by
  intro ⟨g1, x1⟩ ⟨g2, x2⟩ h
  have h' : (g1 : Matrix (Fin 2) (Fin 2) ℤ) * hnfMat m x1 = (g2 : Matrix (Fin 2) (Fin 2) ℤ) * hnfMat m x2 :=
    congrArg Subtype.val h
  have h2 : ((g2⁻¹ * g1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * hnfMat m x1 = hnfMat m x2 := by
    rw [hv_cm, Matrix.mul_assoc, h', ← Matrix.mul_assoc,
      ← hv_cm, inv_mul_cancel, hv_c1, Matrix.one_mul]
  obtain ⟨hg, hx⟩ := hv_uniq m hm _ x1 x2 h2
  rw [inv_mul_eq_one] at hg
  rw [hg, hx]

/-- The first reduction step: clear the lower left entry. -/
theorem hv_bez (u v : ℤ) (hne : ¬ (u = 0 ∧ v = 0)) : ∃ α β u' v' : ℤ,
    α * u' - β * (-v') = 1 ∧ 0 < α * u + β * v ∧ -v' * u + u' * v = 0 := by
  have hg0 : Int.gcd u v ≠ 0 := by
    intro h0
    exact hne (Int.gcd_eq_zero_iff.1 h0)
  have hgpos : (0 : ℤ) < (Int.gcd u v : ℤ) := by
    exact_mod_cast Nat.pos_of_ne_zero hg0
  obtain ⟨u', hu'⟩ := Int.gcd_dvd_left (a := u) (b := v)
  obtain ⟨v', hv'⟩ := Int.gcd_dvd_right (a := u) (b := v)
  have hbez := Int.gcd_eq_gcd_ab u v
  have e1 : Int.gcdA u v * u + Int.gcdB u v * v = (Int.gcd u v : ℤ) := by rw [hbez]; ring
  have e2 : (Int.gcd u v : ℤ) * (Int.gcdA u v * u' + Int.gcdB u v * v') = (Int.gcd u v : ℤ) := by
    linear_combination (-(Int.gcdA u v)) * hu' + (-(Int.gcdB u v)) * hv' + e1
  have e3 : Int.gcdA u v * u' + Int.gcdB u v * v' = 1 := by
    exact mul_left_cancel₀ (ne_of_gt hgpos) (e2.trans (mul_one _).symm)
  refine ⟨Int.gcdA u v, Int.gcdB u v, u', v', by linarith, by rw [e1]; exact hgpos, ?_⟩
  linear_combination (-v') * hu' + u' * hv'

theorem hv_step1 (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det ≠ 0) :
    ∃ g : SL(2, ℤ), 0 < ((g : Matrix (Fin 2) (Fin 2) ℤ) * A) 0 0 ∧
      ((g : Matrix (Fin 2) (Fin 2) ℤ) * A) 1 0 = 0 := by
  have hne : ¬ (A 0 0 = 0 ∧ A 1 0 = 0) := by
    rintro ⟨hu, hv⟩
    apply hA
    rw [det_fin_two, hu, hv]
    ring
  obtain ⟨α, β, u', v', hdet1, hpos, hzero⟩ := hv_bez (A 0 0) (A 1 0) hne
  let g : SL(2, ℤ) := ⟨!![α, β; -v', u'], by rw [det_fin_two_of]; exact hdet1⟩
  refine ⟨g, ?_, ?_⟩
  · show 0 < (!![α, β; -v', u'] * A) 0 0
    simp only [mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one, head_cons]
    exact hpos
  · show (!![α, β; -v', u'] * A) 1 0 = 0
    simp only [mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one, head_cons]
    exact hzero

theorem hv_surj (m : ℕ) (hm : 0 < m) : Function.Surjective (hvE m) := by
  intro ⟨A, hA⟩
  have hA0 : A.det ≠ 0 := by rw [hA]; exact_mod_cast hm.ne'
  obtain ⟨g1, hg1, hg2⟩ := hv_step1 A hA0
  set B := (g1 : Matrix (Fin 2) (Fin 2) ℤ) * A with hB
  have hBdet : B.det = m := by
    rw [hB, det_mul, hv_cd, one_mul, hA]
  rw [det_fin_two, hg2, mul_zero, sub_zero] at hBdet
  have hdpos : 0 < B 1 1 := by
    by_contra hneg
    rw [not_lt] at hneg
    have : B 0 0 * B 1 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg1.le hneg
    rw [hBdet] at this
    have : (0 : ℤ) < m := by exact_mod_cast hm
    linarith
  set a := B 0 0
  set d := B 1 1
  set b := B 0 1
  set k := b / d
  let g2 : SL(2, ℤ) := ⟨!![1, -k; 0, 1], by rw [det_fin_two_of]; ring⟩
  -- the divisor
  have hdn : d.toNat ∈ m.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hm.ne'⟩
    refine ⟨a.toNat, ?_⟩
    have : ((d.toNat * a.toNat : ℕ) : ℤ) = (m : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg hdpos.le, Int.toNat_of_nonneg hg1.le, ← hBdet]
      ring
    exact_mod_cast this.symm
  have hbr : 0 ≤ b % d := Int.emod_nonneg b hdpos.ne'
  have hbr2 : b % d < d := Int.emod_lt_of_pos b hdpos
  have hbn : (b % d).toNat < d.toNat := by omega
  let x : HNF m := ⟨⟨d.toNat, hdn⟩, ⟨(b % d).toNat, hbn⟩⟩
  refine ⟨((g2 * g1)⁻¹, x), ?_⟩
  apply Subtype.ext
  show (((g2 * g1)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * hnfMat m x = A
  have key : ((g2 * g1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * A = hnfMat m x := by
    rw [hv_cm, Matrix.mul_assoc, ← hB]
    have hma : ((m / d.toNat : ℕ) : ℤ) = a := by
      have h2 : ((m / d.toNat : ℕ) : ℤ) * ((d.toNat : ℕ) : ℤ) = (m : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hdn)
      rw [Int.toNat_of_nonneg hdpos.le] at h2
      exact mul_right_cancel₀ hdpos.ne' (h2.trans hBdet.symm)
    ext i j
    fin_cases i <;> fin_cases j
    · simp [g2, hnfMat, x, mul_apply, Fin.sum_univ_two, hg2, hma]
      rfl
    · simp [g2, hnfMat, x, mul_apply, Fin.sum_univ_two, Int.toNat_of_nonneg hbr]
      show b + -(k * d) = b % d
      rw [Int.emod_def]; ring
    · simp [g2, hnfMat, x, mul_apply, Fin.sum_univ_two, hg2]
    · simp [g2, hnfMat, x, mul_apply, Fin.sum_univ_two, hg2, Int.toNat_of_nonneg hdpos.le]
      rfl
  rw [← key, ← Matrix.mul_assoc, ← hv_cm, inv_mul_cancel,
    hv_c1, Matrix.one_mul]

/-- The relation on `SL(2, ℤ)`: same right coset of `Γ⁰(N)`. -/
def RG (N : ℕ) (g g' : SL(2, ℤ)) : Prop := ∃ h ∈ Gamma0Up N, h * g = g'

theorem hv_rel_iff (N m : ℕ) (hm : 0 < m) (p p' : SL(2, ℤ) × HNF m) :
    Rel N m (hvE m p) (hvE m p') ↔ RG N p.1 p'.1 ∧ p.2 = p'.2 := by
  constructor
  · rintro ⟨h, hh, heq⟩
    have : hvE m (h * p.1, p.2) = hvE m p' := by
      apply Subtype.ext
      show ((h * p.1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * hnfMat m p.2 = _
      rw [hv_cm, Matrix.mul_assoc]
      exact heq
    have := hv_inj m hm this
    rw [Prod.ext_iff] at this
    exact ⟨⟨h, hh, this.1⟩, this.2⟩
  · rintro ⟨⟨h, hh, heq⟩, hx⟩
    refine ⟨h, hh, ?_⟩
    show (h : Matrix (Fin 2) (Fin 2) ℤ) * ((p.1 : Matrix (Fin 2) (Fin 2) ℤ) * hnfMat m p.2) =
      (p'.1 : Matrix (Fin 2) (Fin 2) ℤ) * hnfMat m p'.2
    rw [← Matrix.mul_assoc, ← hv_cm, heq, hx]

def RP (N m : ℕ) (p p' : SL(2, ℤ) × HNF m) : Prop := RG N p.1 p'.1 ∧ p.2 = p'.2

theorem hv_RG_refl (N : ℕ) (g : SL(2, ℤ)) : RG N g g := ⟨1, (Gamma0Up N).one_mem, one_mul g⟩

def hvF (N m : ℕ) : Quot (RP N m) → Quot (RG N) × HNF m :=
  Quot.lift (fun p => (Quot.mk _ p.1, p.2)) (by
    rintro ⟨g, x⟩ ⟨g', x'⟩ ⟨h1, h2⟩
    simp only at h2
    rw [h2, Quot.sound h1])

def hvG (N m : ℕ) : Quot (RG N) × HNF m → Quot (RP N m) :=
  fun q => Quot.lift (fun g => Quot.mk (RP N m) (g, q.2)) (by
    intro g g' h
    exact Quot.sound ⟨h, rfl⟩) q.1

def hvQuotEquiv (N m : ℕ) : Quot (RP N m) ≃ Quot (RG N) × HNF m where
  toFun := hvF N m
  invFun := hvG N m
  left_inv := by
    intro q
    induction q using Quot.ind
    rfl
  right_inv := by
    rintro ⟨q, x⟩
    induction q using Quot.ind
    rfl

theorem hv_card_RG (N : ℕ) : Nat.card (Quot (RG N)) = (Gamma0Up N).index := by
  have e : Quot (RG N) ≃ Quotient (QuotientGroup.rightRel (Gamma0Up N)) :=
    Quot.congr (Equiv.refl _) (by
      intro g g'
      show RG N g g' ↔ QuotientGroup.rightRel (Gamma0Up N) g g'
      rw [QuotientGroup.rightRel_apply]
      constructor
      · rintro ⟨h, hh, rfl⟩
        rw [mul_inv_cancel_right]; exact hh
      · intro h
        exact ⟨g' * g⁻¹, h, inv_mul_cancel_right g' g⟩)
  rw [Nat.card_congr (e.trans (QuotientGroup.quotientRightRelEquivQuotientLeftRel _))]
  rfl

def hvS : SL(2, ℤ) := ⟨!![0, -1; 1, 0], by rw [det_fin_two_of]; norm_num⟩

def hvS' : SL(2, ℤ) := ⟨!![0, 1; -1, 0], by rw [det_fin_two_of]; norm_num⟩

theorem hv_Sinv : hvS⁻¹ = hvS' := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  rw [hv_cm, hv_c1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hvS, hvS', mul_apply, Fin.sum_univ_two]

theorem hv_index (N : ℕ) : (Gamma0Up N).index = (CongruenceSubgroup.Gamma0 N).index := by
  have : Gamma0Up N = (CongruenceSubgroup.Gamma0 N).map (MulAut.conj hvS).toMonoidHom := by
    ext g
    rw [Subgroup.mem_map_equiv, CongruenceSubgroup.Gamma0_mem]
    show (N : ℤ) ∣ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 ↔ _
    have hc : (((MulAut.conj hvS).symm g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 =
        -((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1) := by
      rw [MulAut.conj_symm_apply, hv_Sinv, hv_cm, hv_cm]
      simp [hvS, hvS', mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
    rw [hc, Int.cast_neg, neg_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [this, MulEquiv.toMonoidHom_eq_coe, Subgroup.index_map_equiv]

theorem hv_card_hnf (m : ℕ) : Nat.card (HNF m) = ArithmeticFunction.sigma 1 m := by
  rw [Nat.card_sigma, ArithmeticFunction.sigma_one_apply]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact Finset.sum_coe_sort m.divisors (fun d => d)

end OMA.S_mo_186745

theorem OMA.solution : type_of% @OMA.S_mo_186745.main := by
  intro N m _ hm
  have e1 : Quot (OMA.S_mo_186745.Rel N m) ≃ Quot (OMA.S_mo_186745.RP N m) :=
    (Quot.congr (Equiv.ofBijective _ ⟨OMA.S_mo_186745.hv_inj m hm, OMA.S_mo_186745.hv_surj m hm⟩)
      (fun p p' => (OMA.S_mo_186745.hv_rel_iff N m hm p p').symm)).symm
  rw [Nat.card_congr (e1.trans (OMA.S_mo_186745.hvQuotEquiv N m)), Nat.card_prod,
    OMA.S_mo_186745.hv_card_RG, OMA.S_mo_186745.hv_index, OMA.S_mo_186745.hv_card_hnf]
