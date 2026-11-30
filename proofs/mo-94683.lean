import OMAStatements.S_mo_94683
import Mathlib

open OMA.S_mo_94683

namespace OMA.S14I

variable {H K : Type} [Group H] [Group K] [Finite H] [Finite K]

theorem snd_one (hc : (Nat.card H).Coprime (Nat.card K)) (φ : H × K ≃* H × K) (h : H) :
    (φ (h, 1)).2 = 1 := by
  have h1 : (φ (h, 1)).2 ^ Nat.card H = 1 := by
    have : φ (h, 1) ^ Nat.card H = 1 := by
      rw [← map_pow, Prod.pow_mk, pow_card_eq_one', one_pow, Prod.mk_one_one, map_one]
    exact congrArg Prod.snd this
  have h2 : (φ (h, 1)).2 ^ Nat.card K = 1 := pow_card_eq_one'
  have : (φ (h, 1)).2 ^ Nat.gcd (Nat.card H) (Nat.card K) = 1 := pow_gcd_eq_one.mpr ⟨h1, h2⟩
  rwa [hc, pow_one] at this

theorem fst_one (hc : (Nat.card H).Coprime (Nat.card K)) (φ : H × K ≃* H × K) (k : K) :
    (φ (1, k)).1 = 1 := by
  have h1 : (φ (1, k)).1 ^ Nat.card K = 1 := by
    have : φ (1, k) ^ Nat.card K = 1 := by
      rw [← map_pow, Prod.pow_mk, pow_card_eq_one', one_pow, Prod.mk_one_one, map_one]
    exact congrArg Prod.fst this
  have h2 : (φ (1, k)).1 ^ Nat.card H = 1 := pow_card_eq_one'
  have : (φ (1, k)).1 ^ Nat.gcd (Nat.card H) (Nat.card K) = 1 := pow_gcd_eq_one.mpr ⟨h2, h1⟩
  rwa [hc, pow_one] at this

theorem eqH (hc : (Nat.card H).Coprime (Nat.card K)) (φ : H × K ≃* H × K) (h : H) :
    φ (h, 1) = ((φ (h, 1)).1, 1) := Prod.ext rfl (snd_one hc φ h)

theorem eqK (hc : (Nat.card H).Coprime (Nat.card K)) (φ : H × K ≃* H × K) (k : K) :
    φ (1, k) = (1, (φ (1, k)).2) := Prod.ext (fst_one hc φ k) rfl

def resH (hc : (Nat.card H).Coprime (Nat.card K)) (φ : H × K ≃* H × K) : H ≃* H where
  toFun h := (φ (h, 1)).1
  invFun h := (φ.symm (h, 1)).1
  left_inv h := by
    show (φ.symm ((φ (h, 1)).1, 1)).1 = h
    rw [← eqH hc φ h, MulEquiv.symm_apply_apply]
  right_inv h := by
    show (φ ((φ.symm (h, 1)).1, 1)).1 = h
    rw [← eqH hc φ.symm h, MulEquiv.apply_symm_apply]
  map_mul' a b := by
    show (φ (a * b, 1)).1 = (φ (a, 1)).1 * (φ (b, 1)).1
    rw [show ((a * b, 1) : H × K) = (a, 1) * (b, 1) by simp, map_mul, Prod.fst_mul]

def resK (hc : (Nat.card H).Coprime (Nat.card K)) (φ : H × K ≃* H × K) : K ≃* K where
  toFun k := (φ (1, k)).2
  invFun k := (φ.symm (1, k)).2
  left_inv k := by
    show (φ.symm (1, (φ (1, k)).2)).2 = k
    rw [← eqK hc φ k, MulEquiv.symm_apply_apply]
  right_inv k := by
    show (φ (1, (φ.symm (1, k)).2)).2 = k
    rw [← eqK hc φ.symm k, MulEquiv.apply_symm_apply]
  map_mul' a b := by
    show (φ (1, a * b)).2 = (φ (1, a)).2 * (φ (1, b)).2
    rw [show ((1, a * b) : H × K) = (1, a) * (1, b) by simp, map_mul, Prod.snd_mul]

theorem decomp (hc : (Nat.card H).Coprime (Nat.card K)) (φ : H × K ≃* H × K) (x : H × K) :
    φ x = (resH hc φ x.1, resK hc φ x.2) := by
  have : x = (x.1, 1) * (1, x.2) := by simp
  rw [this, map_mul, eqH hc φ, eqK hc φ]
  simp [resH, resK]

end OMA.S14I

open OMA.S14I in
theorem OMA.solution : type_of% @OMA.S_mo_94683.main := by
  intro H K _ _ _ _ hc
  refine ⟨{
    toFun := fun φ => (resH hc φ, resK hc φ)
    invFun := fun p => MulEquiv.prodCongr p.1 p.2
    left_inv := fun φ => by
      ext x
      · show resH hc φ x.1 = (φ x).1
        rw [decomp hc φ x]
      · show resK hc φ x.2 = (φ x).2
        rw [decomp hc φ x]
    right_inv := fun p => by
      ext h
      · rfl
      · rfl
    map_mul' := fun φ ψ => by
      ext h
      · show (φ (ψ (h, 1))).1 = (φ ((ψ (h, 1)).1, 1)).1
        rw [← eqH hc ψ h]
      · show (φ (ψ (1, h))).2 = (φ (1, (ψ (1, h)).2)).2
        rw [← eqK hc ψ h] }⟩
