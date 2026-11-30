import OMAStatements.S_mo_352366
import Mathlib

open OMA.S_mo_352366

theorem OMA.solution : type_of% @OMA.S_mo_352366.main := by
  intro V E _ _ _ _ src tgt w
  let gL : (V → ℝ) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun φ => grad src tgt φ
      map_add' := fun φ ψ => by ext e; simp [grad]; ring
      map_smul' := fun c φ => by ext e; simp [grad]; ring }
  let gE : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ E := (EuclideanSpace.equiv E ℝ).symm.toLinearMap ∘ₗ gL
  let K := LinearMap.range gE
  have hw : (EuclideanSpace.equiv E ℝ).symm w ∈ K ⊔ Kᗮ := by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hw
  obtain ⟨φ, rfl⟩ := hy
  refine ⟨EuclideanSpace.equiv E ℝ z, grad src tgt φ, ?_, ⟨φ, rfl⟩, ?_⟩
  · intro x
    have h0 := Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self gE (Pi.single x 1)) hz
    rw [PiLp.inner_apply] at h0
    have key : ∀ e, inner ℝ ((gE (Pi.single x 1)).ofLp e) (z.ofLp e) =
        ((if tgt e = x then (1:ℝ) else 0) - (if src e = x then 1 else 0)) * z.ofLp e := by
      intro e
      rw [Real.inner_apply]
      show grad src tgt (Pi.single x 1) e * z.ofLp e = _
      simp only [grad, Pi.single_apply]
    simp only [key] at h0
    unfold div
    rw [← Finset.sum_sub_distrib]
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun e _ => ?_
    change _ = _ * z.ofLp e
    split_ifs <;> simp
  · funext e
    have := congrArg (fun t => (EuclideanSpace.equiv E ℝ t) e) hyz
    simp only [map_add, Pi.add_apply, ContinuousLinearEquiv.apply_symm_apply] at this
    rw [← this, Pi.add_apply, add_comm]
    rfl
