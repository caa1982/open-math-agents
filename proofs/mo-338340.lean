import OMAStatements.S_mo_338340
import Mathlib

open OMA.S_mo_338340

theorem hv_mono {V : Type*} (G : SimpleGraph V) (t : ℕ) (A : Set V) :
    Monotone (fun n => (bootstrapStep G t)^[n] A) := by
  apply monotone_nat_of_le_succ
  intro n
  show (bootstrapStep G t)^[n] A ⊆ (bootstrapStep G t)^[n + 1] A
  rw [Function.iterate_succ_apply']
  exact Set.subset_union_left

theorem hv_lt {x : ℕ∞} {t : ℕ} : ¬ (((t + 1 : ℕ) : ℕ∞) ≤ x) ↔ x ≤ t := by
  induction x using ENat.recTopCoe with
  | top => simp
  | coe k => norm_cast; omega

theorem hv_sum (a b : ℕ∞) (d t : ℕ) (h : a + b = d) : a ≤ t ↔ (((d - t : ℕ)) : ℕ∞) ≤ b := by
  induction a using ENat.recTopCoe with
  | top => simp at h
  | coe a =>
    induction b using ENat.recTopCoe with
    | top => simp at h
    | coe b =>
      norm_cast at h ⊢
      omega

theorem OMA.solution : type_of% @OMA.S_mo_338340.main := by
  intro V G t A
  have hstep_sub : ∀ S, S ⊆ bootstrapStep G t S := fun S => Set.subset_union_left
  have closed_iff : ∀ S, BoundsOutside G t S ↔ bootstrapStep G t S = S := by
    intro S
    constructor
    · intro h
      apply Set.Subset.antisymm _ (hstep_sub S)
      rintro v (hv | hv)
      · exact hv
      · by_contra hvS
        exact (hv_lt.2 (h v hvS)) hv
    · intro h v hv
      rw [← hv_lt]
      intro hc
      apply hv
      rw [← h]
      exact Or.inr hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have hfix := (closed_iff A).1 h
      have hit : ∀ n, (bootstrapStep G t)^[n] A = A := fun n => Function.iterate_fixed hfix n
      simp only [bootstrapClosure, hit, Set.iUnion_const]
    · intro h
      apply (closed_iff A).2
      apply Set.Subset.antisymm _ (hstep_sub A)
      calc bootstrapStep G t A = (bootstrapStep G t)^[1] A := rfl
        _ ⊆ bootstrapClosure G t A := Set.subset_iUnion (fun n => (bootstrapStep G t)^[n] A) 1
        _ = A := h
  · exact Set.subset_iUnion (fun n => (bootstrapStep G t)^[n] A) 0
  · intro v hv
    rw [← hv_lt]
    intro hc
    obtain ⟨s, hs_sub, hs_card⟩ := Set.exists_subset_encard_eq hc
    have hfin : s.Finite := Set.finite_of_encard_eq_coe hs_card
    have hex : ∀ x ∈ s, ∃ n, x ∈ (bootstrapStep G t)^[n] A :=
      fun x hx => Set.mem_iUnion.1 (hs_sub hx).2
    choose! g hg using hex
    obtain ⟨N, hN⟩ := (hfin.image g).bddAbove
    have hsN : s ⊆ G.neighborSet v ∩ (bootstrapStep G t)^[N] A := fun x hx =>
      ⟨(hs_sub hx).1, hv_mono G t A (hN ⟨x, hx, rfl⟩) (hg x hx)⟩
    have hle : (((t + 1 : ℕ)) : ℕ∞) ≤ (G.neighborSet v ∩ (bootstrapStep G t)^[N] A).encard := by
      rw [← hs_card]; exact Set.encard_mono hsN
    apply hv
    refine Set.mem_iUnion.2 ⟨N + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Or.inr hle
  · intro B hAB hB
    refine Set.iUnion_subset (fun n => ?_)
    induction n with
    | zero => exact hAB
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rintro v (hv | hv)
      · exact ih hv
      · by_contra hvB
        exact (hv_lt.2 (hB v hvB)) (le_trans hv (Set.encard_mono (Set.inter_subset_inter_right _ ih)))
  · intro d hd
    have key : ∀ v, (G.neighborSet v ∩ A).encard + (G.neighborSet v ∩ Aᶜ).encard = d := by
      intro v
      rw [← Set.sdiff_eq, add_comm, Set.encard_sdiff_add_encard_inter, hd v]
    constructor
    · intro h v hv
      exact (hv_sum _ _ d t (key v)).1 (h v hv)
    · intro h v hv
      exact (hv_sum _ _ d t (key v)).2 (h v hv)
