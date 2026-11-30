import OMAStatements.S_mo_479400
import Mathlib

open OMA.S_mo_479400

open Module in
theorem OMA.solution : type_of% @OMA.S_mo_479400.main := by
  intro m n k W hkm
  let Sk : Submodule ℝ (Space m) :=
    { carrier := {y | ∀ i : Fin m, k ≤ i.val → y i = 0}
      add_mem' := by
        intro a b ha hb i hi
        simp [ha i hi, hb i hi]
      zero_mem' := by
        intro i _
        simp
      smul_mem' := by
        intro c a ha i hi
        simp [ha i hi] }
  constructor
  · intro hd
    let V := LinearMap.range W
    let bV := stdOrthonormalBasis ℝ V
    have hdm : finrank ℝ V ≤ m := hd.trans hkm
    let g : Fin (finrank ℝ V) → Space m := fun j => EuclideanSpace.single (Fin.castLE hdm j) 1
    let f : V →ₗ[ℝ] Space m := bV.toBasis.constr ℝ g
    have hfg : f ∘ bV.toBasis = g := by
      funext j
      simp [f]
    have hf : Orthonormal ℝ (f ∘ bV.toBasis) := by
      rw [hfg]
      exact (EuclideanSpace.orthonormal_single).comp _ (Fin.castLE_injective hdm)
    have hv : Orthonormal ℝ bV.toBasis := by
      rw [OrthonormalBasis.coe_toBasis]
      exact bV.orthonormal
    let L : V →ₗᵢ[ℝ] Space m := f.isometryOfOrthonormal hv hf
    let Qe := L.extend.toLinearIsometryEquiv rfl
    have hg : ∀ j, g j ∈ Sk := by
      intro j i hi
      show (EuclideanSpace.single (Fin.castLE hdm j) (1 : ℝ)) i = 0
      rw [EuclideanSpace.single_apply, if_neg]
      intro e
      have := congrArg Fin.val e
      simp at this
      have := j.isLt
      have hd' : finrank ℝ V ≤ k := hd
      omega
    have hmem : ∀ v : V, f v ∈ Sk := by
      intro v
      rw [Basis.constr_apply_fintype]
      exact Sk.sum_mem (fun j _ => Sk.smul_mem _ (hg j))
    refine ⟨Qe.symm, ?_, ?_⟩
    · intro x i hi
      rw [LinearIsometryEquiv.symm_symm]
      have : Qe (W x) = f ⟨W x, LinearMap.mem_range_self W x⟩ := by
        simp only [Qe, LinearIsometry.coe_toLinearIsometryEquiv]
        exact LinearIsometry.extend_apply L ⟨W x, LinearMap.mem_range_self W x⟩
      rw [this]
      exact hmem _ i hi
    · intro X x
      simp
  · rintro ⟨P, hP, _⟩
    let h : LinearMap.range W →ₗ[ℝ] (Fin k → ℝ) := LinearMap.pi (fun j =>
      (EuclideanSpace.proj (Fin.castLE hkm j) : Space m →L[ℝ] ℝ).toLinearMap ∘ₗ
        P.symm.toLinearEquiv.toLinearMap ∘ₗ (LinearMap.range W).subtype)
    have hinj : Function.Injective h := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨y, x, rfl⟩ hy
      have h0 : P.symm (W x) = 0 := by
        ext i
        by_cases hi : k ≤ i.val
        · simp [hP x i hi]
        · have := congrFun hy ⟨i.val, by omega⟩
          simpa [h] using this
      have : W x = 0 := by
        have := congrArg P h0
        simpa using this
      exact Subtype.ext this
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simpa using this
