import OMAStatements.S_mo_177195
import Mathlib

open NumberField TensorProduct OMA.S_mo_177195

namespace M4_177195

open IsDedekindDomain IsCyclotomicExtension

abbrev K := CyclotomicField 4 ℚ

instance cyc4 : IsCyclotomicExtension {4} ℚ K := CyclotomicField.isCyclotomicExtension 4 ℚ

noncomputable abbrev A := (∅ : Set (HeightOneSpectrum (𝓞 K))).integer K

lemma hζ : IsPrimitiveRoot (zeta 4 ℚ K) 4 := zeta_spec 4 ℚ K

noncomputable abbrev pb : PowerBasis ℤ (𝓞 K) := hζ.integralPowerBasis

lemma pb_dim : pb.dim = 2 := by
  show hζ.integralPowerBasis.dim = 2
  rw [IsPrimitiveRoot.integralPowerBasis_dim]; decide

noncomputable def z : 𝓞 K := hζ.toInteger

lemma z_sq : z ^ 2 = -1 := by
  have h := hζ.toInteger_isPrimitiveRoot
  have h4 : z ^ 4 = 1 := h.pow_eq_one
  have h2 : z ^ 2 ≠ 1 := h.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have : (z ^ 2 - 1) * (z ^ 2 + 1) = 0 := by
    have : (z ^ 2 - 1) * (z ^ 2 + 1) = z ^ 4 - 1 := by ring
    rw [this, h4, sub_self]
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd (sub_eq_zero.mp h') h2
  · exact eq_neg_of_add_eq_zero_left h'

noncomputable def i0 : Fin pb.dim := ⟨0, by rw [pb_dim]; norm_num⟩
noncomputable def i1 : Fin pb.dim := ⟨1, by rw [pb_dim]; norm_num⟩

lemma basis_i0 : pb.basis i0 = 1 := by
  rw [PowerBasis.coe_basis]; simp [i0]

lemma basis_i1 : pb.basis i1 = z := by
  rw [PowerBasis.coe_basis]
  simp only [i1, pow_one]
  exact IsPrimitiveRoot.integralPowerBasis_gen hζ

lemma i0_ne_i1 : i0 ≠ i1 := by
  intro h; have := congrArg Fin.val h; simp [i0, i1] at this

lemma coord1_one : pb.basis.coord i1 1 = 0 := by
  rw [← basis_i0, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, if_neg i0_ne_i1]

lemma coord1_z : pb.basis.coord i1 z = 1 := by
  rw [← basis_i1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

lemma coord0_one : pb.basis.coord i0 1 = 1 := by
  rw [← basis_i0, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

lemma two_not_unit : ¬ IsUnit (2 : 𝓞 K) := by
  rintro ⟨u, hu⟩
  have h1 : (2 : 𝓞 K) * (u⁻¹ : (𝓞 K)ˣ) = 1 := by rw [← hu]; simp
  have h2 := congrArg (pb.basis.coord i0) h1
  rw [coord0_one, show (2 : 𝓞 K) * (u⁻¹ : (𝓞 K)ˣ) = (2 : ℤ) • ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) by
    rw [zsmul_eq_mul]; norm_num, map_zsmul, smul_eq_mul] at h2
  omega

noncomputable def e : A ≃ₐ[𝓞 K] 𝓞 K :=
  (Subalgebra.equivOfEq _ _ (integer_empty (R := 𝓞 K) K)).trans
    (Algebra.botEquivOfInjective (IsFractionRing.injective (𝓞 K) K))

noncomputable def z' : A := e.symm z

lemma z'_sq : z' ^ 2 = -1 := by
  apply e.injective
  rw [map_pow, map_neg, map_one, z', AlgEquiv.apply_symm_apply, z_sq]

lemma two_not_unit' : ¬ IsUnit (2 : A) := by
  intro h
  apply two_not_unit
  have := h.map (e : A →+* 𝓞 K)
  rwa [map_ofNat] at this

noncomputable def φ : A →ₗ[ℤ] ℤ :=
  (pb.basis.coord i1).comp ((e : A →+* 𝓞 K).toIntAlgHom.toLinearMap)

lemma φ_val : φ (1 + z') = 1 := by
  simp only [φ, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    RingHom.toIntAlgHom_apply]
  rw [map_add, map_one]
  simp only [RingHom.coe_coe, z', AlgEquiv.apply_symm_apply]
  rw [map_add, coord1_one, coord1_z, zero_add]

end M4_177195

open M4_177195 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_177195.main) := by
  intro h
  obtain ⟨𝔭, h𝔭, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(2 : A)})
    (by rw [Ne, Ideal.span_singleton_eq_top]; exact two_not_unit')
  let _ := Ideal.Quotient.field 𝔭
  obtain ⟨m, -, ⟨f⟩⟩ := h K ∅ Set.finite_empty (A ⧸ 𝔭)
  have h2 : (2 : A ⧸ 𝔭) = 0 := by
    have : (2 : A) ∈ 𝔭 := hle (Ideal.subset_span rfl)
    have h' := Ideal.Quotient.eq_zero_iff_mem.mpr this
    rwa [map_ofNat] at h'
  set w : A ⊗[ℤ] (A ⧸ 𝔭) := (1 + z') ⊗ₜ (1 : A ⧸ 𝔭) with hw
  have hw2 : w ^ 2 = 0 := by
    rw [hw, Algebra.TensorProduct.tmul_pow, one_pow]
    have : (1 + z') ^ 2 = (2 : ℤ) • z' := by
      rw [zsmul_eq_mul, add_sq, z'_sq]; push_cast; ring
    rw [this, TensorProduct.smul_tmul, zsmul_eq_mul, mul_one]
    push_cast
    rw [h2, TensorProduct.tmul_zero]
  have hw0 : w ≠ 0 := by
    intro h0
    let L : A ⊗[ℤ] (A ⧸ 𝔭) →ₗ[ℤ] (A ⧸ 𝔭) := TensorProduct.lift ((LinearMap.lsmul ℤ (A ⧸ 𝔭)).comp φ)
    have hL : L w = 1 := by
      show TensorProduct.lift _ ((1 + z') ⊗ₜ (1 : A ⧸ 𝔭)) = 1
      rw [TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.lsmul_apply, φ_val, one_smul]
    rw [h0, map_zero] at hL
    exact zero_ne_one hL
  have hnil : IsNilpotent (f w) := ⟨2, by rw [← map_pow, hw2, map_zero]⟩
  have := IsReduced.eq_zero _ hnil
  exact hw0 (f.injective (by rw [this, map_zero]))
