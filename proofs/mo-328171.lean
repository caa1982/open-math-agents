import OMAStatements.S_mo_328171
import Mathlib

open OMA.S_mo_328171

namespace OMA.S14N

open OMA.S_mo_328171

theorem absCenter_central {G : Type*} [Group G] {z : G} (hz : z ∈ absCenter G) (h : G) :
    h * z = z * h := by
  have := hz (MulAut.conj h)
  rw [MulAut.conj_apply] at this
  calc h * z = h * z * h⁻¹ * h := by group
    _ = z * h := by rw [this]

theorem conj_mem_centVar {G : Type*} [Group G] (b : G) : MulAut.conj b ∈ centVar G := by
  intro β hβ
  ext x
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]
  have hb := hβ b
  have hc := absCenter_central hb
  set z := b⁻¹ * β b with hz
  have hβb : β b = b * z := by rw [hz]; group
  rw [hβb]
  have h1 := hc (β x)
  symm
  calc b * z * β x * (b * z)⁻¹ = b * (z * β x) * z⁻¹ * b⁻¹ := by group
    _ = b * (β x * z) * z⁻¹ * b⁻¹ := by rw [h1]
    _ = b * β x * b⁻¹ := by group

theorem centVar_conj {G : Type*} [Group G] (σ : MulAut G) {α : MulAut G} (hα : α ∈ centVar G) :
    σ * α * σ⁻¹ ∈ centVar G := by
  intro β hβ
  have hβ' : σ⁻¹ * β * σ ∈ absCentralAut G := by
    intro g
    have h1 := hβ (σ g)
    have : g⁻¹ * (σ⁻¹ * β * σ) g = σ⁻¹ ((σ g)⁻¹ * β (σ g)) := by
      simp [MulAut.mul_apply, map_mul, map_inv]
    rw [this]
    intro τ
    have h2 := h1 (σ * τ * σ⁻¹)
    have h3 : (σ * τ * σ⁻¹) ((σ g)⁻¹ * β (σ g)) = σ (τ (σ⁻¹ ((σ g)⁻¹ * β (σ g)))) := rfl
    rw [h3] at h2
    have h4 := congrArg (fun y => σ⁻¹ y) h2
    simpa using h4
  have hc := hα _ hβ'
  calc σ * α * σ⁻¹ * β = σ * (α * (σ⁻¹ * β * σ)) * σ⁻¹ := by group
    _ = σ * ((σ⁻¹ * β * σ) * α) * σ⁻¹ := by rw [hc]
    _ = β * (σ * α * σ⁻¹) := by group

end OMA.S14N

open OMA.S14N in
theorem OMA.solution : type_of% @OMA.S_mo_328171.main := by
  intro G _
  refine ⟨?_, ?_⟩
  · rw [Subgroup.characteristic_iff_map_le]
    intro σ
    unfold E
    rw [MonoidHom.map_closure]
    apply Subgroup.closure_mono
    rintro _ ⟨z, ⟨g, α, hα, rfl⟩, rfl⟩
    refine ⟨σ g, σ * α * σ⁻¹, centVar_conj σ hα, ?_⟩
    simp [MulAut.mul_apply, map_mul, map_inv]
  · unfold commutator
    rw [Subgroup.commutator_def]
    apply Subgroup.closure_le _ |>.mpr
    rintro _ ⟨a, _, b, _, rfl⟩
    apply Subgroup.subset_closure
    refine ⟨a⁻¹, MulAut.conj b, conj_mem_centVar b, ?_⟩
    simp only [MulAut.conj_apply, commutatorElement_def, inv_inv]
    group
