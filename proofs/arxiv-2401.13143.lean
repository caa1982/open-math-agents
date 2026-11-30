import OMAStatements.S_arxiv_2401_13143
import Mathlib

open OMA.S_arxiv_2401_13143

namespace OMA.P_arxiv_2401_13143

variable {N n : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin n))

theorem span_eq (J : Finset (Fin N)) :
    Submodule.span ℝ (x '' (J : Set (Fin N))) = ⨆ j, ⨆ (_ : j ∈ J), Submodule.span ℝ {x j} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj
      (Submodule.mem_span_singleton_self _))
  · exact iSup_le fun j => iSup_le fun hj => Submodule.span_le.2
      (Set.singleton_subset_iff.2 (Submodule.subset_span ⟨j, hj, rfl⟩))

theorem perp (J : Finset (Fin N)) :
    (intersectionSubspace x J)ᗮ = Submodule.span ℝ (x '' (J : Set (Fin N))) := by
  unfold intersectionSubspace
  have e : (⨅ j, ⨅ (_ : j ∈ J), (Submodule.span ℝ {x j})ᗮ) =
      (⨆ j, ⨆ (_ : j ∈ J), Submodule.span ℝ {x j})ᗮ := by
    rw [← Submodule.iInf_orthogonal]
    congr 1
    funext j
    by_cases hj : j ∈ J
    · simp [hj]
    · simp [hj]
  rw [e, ← span_eq, Submodule.orthogonal_orthogonal]

end OMA.P_arxiv_2401_13143

open OMA.P_arxiv_2401_13143 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2401_13143.main := by
  intro N n x
  apply Set.ncard_le_ncard_of_injOn (intersectionSubspace x)
  · intro I _; exact ⟨I, rfl⟩
  · intro I hI I' hI' h
    have key : ∀ J : Finset (Fin N), Resilient x J → ∀ j,
        j ∈ J ↔ x j ∈ (intersectionSubspace x J)ᗮ := by
      intro J hJ j
      rw [perp]
      constructor
      · intro hj; exact Submodule.subset_span ⟨j, hj, rfl⟩
      · intro hj; by_contra hn; exact hJ j hn hj
    ext j
    rw [key I hI j, key I' hI' j, h]
