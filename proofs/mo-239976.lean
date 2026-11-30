import OMAStatements.S_mo_239976
import Mathlib

open OMA.S_mo_239976

theorem OMA.solution : type_of% @OMA.S_mo_239976.main := by
  intro n p lo hi x hx
  have hint : ∀ i, IsIntegral ℚ (x i) := fun i => by
    obtain ⟨hirr, -, -, hroot, -⟩ := hx i
    exact (show IsAlgebraic ℚ (x i) from ⟨p i, hirr.ne_zero, hroot⟩).isIntegral
  let K := IntermediateField.adjoin ℚ (Set.range x)
  have : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hint i)
  let pb : PowerBasis ℚ K := Field.powerBasisOfFiniteOfSeparable ℚ K
  have hmem : ∀ i, x i ∈ K := fun i => IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
  let y : Fin n → K := fun i => ⟨x i, hmem i⟩
  have hval : ∀ z : K, K.val z = (z : ℝ) := fun z => rfl
  have hinj : Function.Injective K.val := K.val.toRingHom.injective
  refine ⟨K.val pb.gen, pb.dim, Matrix.of fun i j => pb.basis.repr (y i) j, ?_, ?_, ?_, ?_⟩
  · exact (Algebra.IsIntegral.isIntegral pb.gen).map K.val
  · rw [minpoly.algHom_eq K.val hinj]
    exact pb.natDegree_minpoly
  · intro i
    have h := congrArg K.val (pb.basis.sum_repr (y i))
    rw [map_sum] at h
    rw [show x i = K.val (y i) from rfl, ← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_rat_smul, pb.coe_basis, map_pow, Rat.smul_def]
    rfl
  · have h1 : LinearIndependent ℚ x ↔ LinearIndependent ℚ y := by
      have : x = K.val.toLinearMap ∘ y := rfl
      rw [this, LinearMap.linearIndependent_iff_of_injOn _ hinj.injOn]
    have h2 : LinearIndependent ℚ (fun i => pb.basis.equivFun (y i)) ↔ LinearIndependent ℚ y :=
      LinearMap.linearIndependent_iff_of_injOn pb.basis.equivFun.toLinearMap
        pb.basis.equivFun.injective.injOn
    rw [h1, ← h2, Matrix.rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span,
      Fintype.card_fin, eq_comm]
    rfl
