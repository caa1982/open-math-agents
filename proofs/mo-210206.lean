import OMAStatements.S_mo_210206
import Mathlib

open OMA.S_mo_210206

/-- Part one: the linear form sending every basis vector to 1 (Basis.constr). Part two: pick v
with r v nonzero and put w = (r v)⁻¹ • v; then x - r x • w is the unique kernel component. -/
theorem OMA.solution : type_of% @OMA.S_mo_210206.main := by
  refine ⟨fun d V _ _ b => ⟨b.constr ℝ (fun _ => 1), fun i => by simp⟩, ?_⟩
  intro V _ _ r hr
  obtain ⟨v, hv⟩ : ∃ v, r v ≠ 0 := by
    by_contra h
    push_neg at h
    exact hr (LinearMap.ext h)
  refine ⟨(r v)⁻¹ • v, by simp [hv], ?_⟩
  intro x
  refine ⟨⟨x - r x • ((r v)⁻¹ • v), ?_⟩, by simp, ?_⟩
  · simp [LinearMap.mem_ker, hv]
  · rintro ⟨z, hz⟩ h
    apply Subtype.ext
    show z = x - r x • ((r v)⁻¹ • v)
    rw [eq_sub_iff_add_eq]
    exact h.symm
