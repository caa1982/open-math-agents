import OMAStatements.S_mo_238820
import Mathlib

open OMA.S_mo_238820

namespace HV238820

abbrev KK := AlgebraicClosure (ZMod 2)

theorem torsion (x : KK) (hx : x ≠ 0) : ∃ m : ℕ, 0 < m ∧ x ^ m = 1 := by
  have hint : IsIntegral (ZMod 2) x := Algebra.IsIntegral.isIntegral x
  let L := IntermediateField.adjoin (ZMod 2) ({x} : Set KK)
  haveI : FiniteDimensional (ZMod 2) L := IntermediateField.adjoin.finiteDimensional hint
  haveI : Finite L := Module.finite_of_finite (ZMod 2)
  haveI := Fintype.ofFinite L
  have hxL : x ∈ L := IntermediateField.mem_adjoin_simple_self _ x
  let y : L := ⟨x, hxL⟩
  have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
  refine ⟨Fintype.card L - 1, ?_, ?_⟩
  · have : 1 < Fintype.card L := Fintype.one_lt_card
    omega
  · have := FiniteField.pow_card_sub_one_eq_one y hy
    have h2 := congrArg Subtype.val this
    simpa [y] using h2

theorem tprod_zero (n : ℕ) (hn : 2 ≤ n) (f : Fin n → Additive KKˣ) :
    PiTensorProduct.tprod ℤ f = 0 := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let b : KKˣ := (f i1).toMul
  obtain ⟨m, hm, hbm⟩ := torsion (b : KK) b.ne_zero
  let a : KKˣ := (f i0).toMul
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a : KK) hm
  have hc0 : c ≠ 0 := by
    intro h; rw [h, zero_pow hm.ne'] at hc; exact a.ne_zero hc.symm
  let cu : KKˣ := Units.mk0 c hc0
  have hfa : f i0 = (m : ℤ) • Additive.ofMul cu := by
    rw [natCast_zsmul, ← ofMul_pow]
    apply Additive.toMul.injective
    ext
    simp [cu, a, hc]
  have hbm' : (m : ℤ) • f i1 = 0 := by
    rw [natCast_zsmul]
    apply Additive.toMul.injective
    ext
    simp [b] at hbm ⊢
    exact hbm
  have e1 : f = Function.update f i0 ((m : ℤ) • Additive.ofMul cu) := by
    rw [← hfa, Function.update_eq_self]
  rw [e1, MultilinearMap.map_update_smul]
  set g := Function.update f i0 (Additive.ofMul cu) with hg
  have hgi1 : g i1 = f i1 := by rw [hg, Function.update_of_ne (Ne.symm h01)]
  rw [← Function.update_eq_self i1 g, ← MultilinearMap.map_update_smul, hgi1, hbm',
    MultilinearMap.map_update_zero]

end HV238820

open HV238820 in
theorem OMA.solution : type_of% @OMA.S_mo_238820.main := by
  refine ⟨KK, inferInstance, inferInstance, fun n hn => ?_⟩
  have hz : ∀ t : TensorPower KK n, t = 0 := by
    intro t
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r f => rw [tprod_zero n hn f, smul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [hz x, hz y]
