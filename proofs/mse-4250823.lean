import OMAStatements.S_mse_4250823
import Mathlib

open OMA.S_mse_4250823
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mse_4250823.main := by
  intro _
  refine ⟨?_, ?_⟩
  · rintro X ⟨a, b, hab⟩
    apply summable_of_ne_finset_zero (s := Finset.Icc a b)
    intro i hi
    have hz := hab i (by simpa using hi)
    have : Subsingleton ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℚ) i).obj X) :=
      (ModuleCat.isZero_iff_subsingleton).1 hz
    simp [eulerTerm, Module.finrank_zero_of_subsingleton]
  · let K : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
      { X := fun _ => ModuleCat.of ℚ ℚ
        d := fun _ _ => 0
        shape := fun _ _ _ => rfl
        d_comp_d' := fun _ _ _ _ _ => by simp }
    have hH : ∀ i : ℤ, Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℚ) i).obj
        (DerivedCategory.Q.obj K) ≅ ModuleCat.of ℚ ℚ) := by
      intro i
      refine ⟨(DerivedCategory.homologyFunctorFactors (ModuleCat.{0} ℚ) i).app K ≪≫ ?_⟩
      exact (K.isoHomologyπ (i - 1) i (CochainComplex.prev ℤ i) rfl).symm ≪≫
        K.iCyclesIso i (i + 1) (CochainComplex.next ℤ i) rfl
    refine ⟨DerivedCategory.Q.obj K, hH, fun hs => ?_⟩
    have hone : ∀ i, eulerTerm (DerivedCategory.Q.obj K) i ≠ 0 := by
      intro i
      obtain ⟨e⟩ := hH i
      have hr : Module.finrank ℚ ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℚ) i).obj
          (DerivedCategory.Q.obj K)) = 1 := by
        rw [e.toLinearEquiv.finrank_eq]; simp
      simp only [eulerTerm, hr]
      rcases Int.units_eq_one_or (Int.negOnePow i) with h | h <;> simp [h]
    have ht := hs.tendsto_cofinite_zero
    have := ht (show ({0} : Set ℤ) ∈ nhds (0 : ℤ) from by simp)
    simp at this
    obtain ⟨⟨a, ha⟩, -⟩ := this
    exact hone a (ha a le_rfl)
