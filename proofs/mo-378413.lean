import OMAStatements.S_mo_378413
import Mathlib

open Metric

lemma mo378413_lpc :
    LocallyPathConnectedSpace
      ({x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = 1 ∨ ‖x‖ = 2} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  let F : Set (EuclideanSpace ℝ (Fin 2)) := {x | ‖x‖ = 1 ∨ ‖x‖ = 2}
  let S := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  have h1 : ∀ x : S, (x : EuclideanSpace ℝ (Fin 2)) ∈ F := fun x => Or.inl (by
    have := x.2; rwa [mem_sphere_zero_iff_norm] at this)
  have h2 : ∀ x : S, ((2 : ℝ) • (x : EuclideanSpace ℝ (Fin 2))) ∈ F := fun x => Or.inr (by
    have := x.2; rw [mem_sphere_zero_iff_norm] at this; rw [norm_smul, this]; norm_num)
  let f : S ⊕ S → F := Sum.elim (fun x => ⟨x, h1 x⟩) (fun x => ⟨(2 : ℝ) • (x : EuclideanSpace ℝ (Fin 2)), h2 x⟩)
  have hcont : Continuous f := by
    apply continuous_sum_dom.mpr
    constructor
    · exact Continuous.subtype_mk continuous_subtype_val _
    · exact Continuous.subtype_mk ((continuous_const : Continuous fun _ : S => (2 : ℝ)).smul
        continuous_subtype_val) _
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy | hy⟩
    · exact ⟨Sum.inl ⟨y, by rw [mem_sphere_zero_iff_norm]; exact hy⟩, rfl⟩
    · refine ⟨Sum.inr ⟨(1 / 2 : ℝ) • y, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, hy]; norm_num
      · apply Subtype.ext
        simp only [f, Sum.elim_inr]
        rw [smul_smul]; norm_num
  have hq : Topology.IsQuotientMap f := by
    rw [Topology.isQuotientMap_iff_isClosed]
    refine ⟨hsurj, fun s => ⟨fun h => h.preimage hcont, fun h => ?_⟩⟩
    have := hcont.isClosedMap _ h
    rwa [Set.image_preimage_eq s hsurj] at this
  exact hq.locallyPathConnectedSpace

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378413.main) := by
  intro H
  let U₂ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 < ‖x‖ ∧ ‖x‖ < 2}
  let U₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | ‖x‖ < 2 ∧ ‖x‖ ≠ 1}
  have ho1 : IsOpen U₁ :=
    (isOpen_lt continuous_norm continuous_const).inter (isOpen_ne_fun continuous_norm continuous_const)
  have ho2 : IsOpen U₂ :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hb1 : Bornology.IsBounded U₁ :=
    (isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
      (fun x hx => by rw [mem_ball, dist_zero_right]; exact hx.1)
  have hb2 : Bornology.IsBounded U₂ :=
    (isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
      (fun x hx => by rw [mem_ball, dist_zero_right]; exact hx.2)
  have h21 : U₂ ⊆ U₁ := fun x hx => ⟨hx.2, by have := hx.1; intro h; linarith⟩
  -- closures
  have hc2 : closure U₂ ⊆ {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2} := by
    apply closure_minimal
    · exact fun x hx => ⟨hx.1.le, hx.2.le⟩
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
  have hc1 : closure U₁ ⊆ closedBall 0 2 := by
    apply closure_minimal
    · exact fun x hx => by rw [mem_closedBall, dist_zero_right]; exact hx.1.le
    · exact isClosed_closedBall
  have hs1 : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 → x ∈ closure U₂ := by
    intro x hx
    have hxf : x ∈ frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      rw [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm]; exact hx
    rw [frontier_eq_closure_inter_closure] at hxf
    have hb : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
      rw [mem_ball, dist_zero_right, hx]; norm_num
    have := isOpen_ball.inter_closure ⟨hb, hxf.2⟩
    refine closure_mono ?_ this
    intro y ⟨hy1, hy2⟩
    rw [mem_ball, dist_zero_right] at hy1
    rw [Set.mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hy2
    exact ⟨hy2, hy1⟩
  have hs2 : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 2 → x ∈ closure U₂ := by
    intro x hx
    have hxc : x ∈ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 2) := by
      rw [closure_ball _ two_ne_zero, mem_closedBall, dist_zero_right, hx]
    have hxo : x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
      rw [Set.mem_compl_iff, mem_closedBall, dist_zero_right, hx]; norm_num
    have := isClosed_closedBall.isOpen_compl.inter_closure ⟨hxo, hxc⟩
    refine closure_mono ?_ this
    intro y ⟨hy1, hy2⟩
    rw [mem_ball, dist_zero_right] at hy2
    rw [Set.mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hy1
    exact ⟨hy1, hy2⟩
  have hs1' : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ = 1 → x ∈ closure U₁ := by
    intro x hx
    have hxc : x ∈ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      rw [closure_ball _ one_ne_zero, mem_closedBall, dist_zero_right, hx]
    refine closure_mono ?_ hxc
    intro y hy
    rw [mem_ball, dist_zero_right] at hy
    exact ⟨by linarith, ne_of_lt hy⟩
  have hfr1 : frontier U₁ = {x | ‖x‖ = 1 ∨ ‖x‖ = 2} := by
    ext x
    rw [ho1.frontier_eq]
    constructor
    · rintro ⟨hc, hn⟩
      have := hc1 hc
      rw [mem_closedBall, dist_zero_right] at this
      by_contra hne
      simp only [Set.mem_ofPred_eq, not_or] at hne
      exact hn ⟨lt_of_le_of_ne this hne.2, hne.1⟩
    · rintro (hx | hx)
      · exact ⟨hs1' x hx, fun h => h.2 hx⟩
      · exact ⟨closure_mono h21 (hs2 x hx), fun h => by have := h.1; linarith⟩
  have hfr2 : frontier U₂ = {x | ‖x‖ = 1 ∨ ‖x‖ = 2} := by
    ext x
    rw [ho2.frontier_eq]
    constructor
    · rintro ⟨hc, hn⟩
      have := hc2 hc
      by_contra hne
      simp only [Set.mem_ofPred_eq, not_or] at hne
      exact hn ⟨lt_of_le_of_ne this.1 (Ne.symm hne.1), lt_of_le_of_ne this.2 hne.2⟩
    · rintro (hx | hx)
      · exact ⟨hs1 x hx, fun h => by have := h.1; linarith⟩
      · exact ⟨hs2 x hx, fun h => by have := h.2; linarith⟩
  have hlpc : LocallyPathConnectedSpace (frontier U₁) := by
    rw [hfr1]; exact mo378413_lpc
  have heq := H U₁ U₂ ho1 ho2 hb1 hb2 (hfr1.trans hfr2.symm) hlpc
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U₁ := ⟨by simp, by simp⟩
  rw [heq] at h0
  have := h0.1
  rw [norm_zero] at this
  linarith
