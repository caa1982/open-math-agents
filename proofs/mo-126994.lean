import OMAStatements.S_mo_126994
import Mathlib

open OMA.S_mo_126994

open MeasureTheory

theorem hv_univ (m : Measure Bool) : m Set.univ = m {true} + m {false} := by
  have h : (Set.univ : Set Bool) = {true} ∪ {false} := by
    ext b; cases b <;> simp
  rw [h, measure_union (by simp) (measurableSet_singleton false)]

/-- The constant map from the two-point space to the one-point space (a generic
non-injective map, not a degenerate case): pushforward along it preserves neither
binary infima nor binary suprema of measures, so it has neither a left nor a right
adjoint. -/
theorem OMA.solution : type_of% @OMA.S_mo_126994.main := by
  intro h
  have hf : Measurable (fun _ : Bool => ()) := measurable_const
  have hmap : ∀ m : Measure Bool, (Measure.map (fun _ : Bool => ()) m) Set.univ = m Set.univ := by
    intro m
    rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ]
  have hd : ∀ b : Bool, Measure.map (fun _ : Bool => ()) (Measure.dirac b) = Measure.dirac () := by
    intro b
    rw [Measure.map_dirac' hf b]
  rcases h Bool Unit (fun _ => ()) hf with ⟨L, hL⟩ | ⟨R, hR⟩
  · have e := hL.u_inf (b₁ := Measure.dirac true) (b₂ := Measure.dirac false)
    rw [hd, hd, inf_idem] at e
    have e2 := congrArg (fun m : Measure Unit => m Set.univ) e
    rw [hmap, hv_univ] at e2
    have a1 : (Measure.dirac true ⊓ Measure.dirac false : Measure Bool) {true} ≤
        Measure.dirac false {true} := Measure.le_iff'.1 inf_le_right {true}
    have a2 : (Measure.dirac true ⊓ Measure.dirac false : Measure Bool) {false} ≤
        Measure.dirac true {false} := Measure.le_iff'.1 inf_le_left {false}
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)] at a1 a2
    simp at a1 a2
    rw [a1, a2] at e2
    simp at e2
  · have e := hR.l_sup (a₁ := Measure.dirac true) (a₂ := Measure.dirac false)
    rw [hd, hd, sup_idem] at e
    have e2 := congrArg (fun m : Measure Unit => m Set.univ) e
    rw [hmap, hv_univ] at e2
    have a1 : Measure.dirac true {true} ≤
        (Measure.dirac true ⊔ Measure.dirac false : Measure Bool) {true} :=
      Measure.le_iff'.1 le_sup_left {true}
    have a2 : Measure.dirac false {false} ≤
        (Measure.dirac true ⊔ Measure.dirac false : Measure Bool) {false} :=
      Measure.le_iff'.1 le_sup_right {false}
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)] at a1 a2
    simp at a1 a2 e2
    have h2 : (2 : ENNReal) ≤ 1 := by
      calc (2 : ENNReal) = 1 + 1 := by norm_num
        _ ≤ _ := add_le_add a1 a2
        _ = 1 := e2
    norm_num at h2
