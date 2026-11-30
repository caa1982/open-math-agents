import OMAStatements.S_mo_207157
import Mathlib

open OMA.S_mo_207157

theorem OMA.solution : type_of% @OMA.S_mo_207157.main := by
  refine ⟨?_, ?_⟩
  · intro n s hs x
    have hM : vertexMixtures s = convexHull ℝ (s : Set (E n)) := by
      rw [Finset.convexHull_eq]
      ext y
      simp only [vertexMixtures, Set.mem_setOf_eq]
      constructor
      · rintro ⟨w, h0, h1, h2⟩
        refine ⟨w, h0, h1, ?_⟩
        rw [Finset.centerMass, h1, inv_one, one_smul]
        simpa using h2
      · rintro ⟨w, h0, h1, h2⟩
        refine ⟨w, h0, h1, ?_⟩
        rw [Finset.centerMass, h1, inv_one, one_smul] at h2
        simpa using h2
    have hne : (convexHull ℝ (s : Set (E n))).Nonempty := (convexHull_nonempty_iff).mpr (by simpa using hs)
    have hcl : IsClosed (convexHull ℝ (s : Set (E n))) := s.finite_toSet.isClosed_convexHull ℝ
    unfold fromVertices
    rw [hM]
    constructor
    · intro h
      have h0 : Metric.infDist x (convexHull ℝ (s : Set (E n))) = 0 :=
        le_antisymm (by linarith) Metric.infDist_nonneg
      rw [← hcl.closure_eq]
      exact (Metric.mem_closure_iff_infDist_zero hne).mpr h0
    · intro h
      rw [Metric.infDist_zero_of_mem h]
      norm_num
  · intro n m a b x
    unfold fromHalfspaces
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ max 0 (a i x - b i) := fun i _ => le_max_left _ _
    constructor
    · intro h i
      have hs : ∑ i : Fin m, max 0 (a i x - b i) = 0 :=
        le_antisymm (by linarith) (Finset.sum_nonneg hnn)
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hs i (Finset.mem_univ i)
      have h2 : a i x - b i ≤ 0 := by rw [max_eq_left_iff] at this; exact this
      linarith
    · intro h
      have : ∑ i : Fin m, max 0 (a i x - b i) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact max_eq_left (by linarith [h i])
      rw [this]; norm_num
