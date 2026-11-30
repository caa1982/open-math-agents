import OMAStatements.S_mo_81933
import Mathlib

open OMA.S_mo_81933

/-!
False, for a reason independent of the derivative bounds: the ambient space of bounded functions on
`[-1, 1]` with the sup norm (like `L^∞[-1, 1]` in the question) is not separable, while the union of
countably many finite-dimensional subspaces is separable, and a space with a dense separable subset
is separable. Non-separability: the point masses `δ_t` (`t ∈ [-1, 1]`) are pairwise at sup distance
`1`, so the balls of radius `1/2` around them are uncountably many disjoint open sets.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_81933.main) := by
  intro h
  obtain ⟨U, hfin, -, -, hdense, -⟩ := h 1 one_pos
  have hsep : ∀ n, TopologicalSpace.IsSeparable (U n : Set BoundedFuncs) := by
    intro n
    have : FiniteDimensional ℝ (U n) := hfin n
    have : ProperSpace (U n) := FiniteDimensional.proper_real (U n)
    have : SecondCountableTopology (U n) := secondCountable_of_proper
    have hr : (U n : Set BoundedFuncs) = Set.range (fun x : U n => (x : BoundedFuncs)) := by
      ext y
      simp
    rw [hr]
    exact TopologicalSpace.isSeparable_range continuous_subtype_val
  have hU := TopologicalSpace.IsSeparable.iUnion hsep
  have huniv : TopologicalSpace.IsSeparable (Set.univ : Set BoundedFuncs) := by
    rw [← hdense.closure_eq]
    exact TopologicalSpace.isSeparable_closure.2 hU
  have := TopologicalSpace.isSeparable_univ_iff.1 huniv
  let δ : Interval → BoundedFuncs := fun t => lp.single ⊤ t (1 : ℝ)
  have hd : ∀ s t : Interval, s ≠ t → 1 ≤ dist (δ s) (δ t) := by
    intro s t hst
    rw [dist_eq_norm]
    have h1 := lp.norm_apply_le_norm (E := fun _ : Interval => ℝ) ENNReal.top_ne_zero (δ s - δ t) s
    have h2 : (δ s - δ t) s = 1 := by
      rw [lp.coeFn_sub, Pi.sub_apply]
      simp only [δ]
      rw [lp.single_apply_self, lp.single_apply_ne _ _ _ hst]
      norm_num
    rw [h2] at h1
    simpa using h1
  have hc : Countable Interval :=
    Pairwise.countable_of_isOpen_disjoint (s := fun t => Metric.ball (δ t) (1 / 2))
      (fun s t hst => Metric.ball_disjoint_ball (by linarith [hd s t hst]))
      (fun _ => Metric.isOpen_ball) (fun t => ⟨δ t, Metric.mem_ball_self (by norm_num)⟩)
  have hle := Cardinal.mk_le_aleph0_iff.2 hc
  rw [Cardinal.mk_Icc_real (show (-1 : ℝ) < 1 by norm_num)] at hle
  exact absurd hle (not_le.2 Cardinal.aleph0_lt_continuum)
