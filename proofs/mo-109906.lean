import OMAStatements.S_mo_109906
import Mathlib

open OMA.S_mo_109906

theorem OMA.solution : type_of% @OMA.S_mo_109906.main := by
  intro p hp
  have hne : ∀ z ∈ p.roots.toFinset, p.derivative.eval z ≠ 0 := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots'] at hz
    exact hp.eval₂_derivative_ne_zero (RingHom.id ℂ) hz.2
  by_cases hS : (p.roots.toFinset).Nonempty
  · obtain ⟨z0, hz0, hmin⟩ :=
      (p.roots.toFinset).exists_min_image (fun z => ‖p.derivative.eval z‖) hS
    exact ⟨‖p.derivative.eval z0‖, norm_pos_iff.2 (hne z0 hz0), hmin⟩
  · exact ⟨1, one_pos, fun z hz => absurd ⟨z, hz⟩ hS⟩
