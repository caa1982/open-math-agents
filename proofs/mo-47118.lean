import OMAStatements.S_mo_47118
import Mathlib

open OMA.S_mo_47118

namespace OMA.S14E

open OMA.S_mo_47118

/-- The trivial bundle of groups Z/2 (as Bool with xor) over the real line. -/
def G0 : TopGroupoid ℝ (ℝ × Bool) where
  src := Prod.fst
  tgt := Prod.fst
  ident := fun x => (x, false)
  comp := fun g f => (g.1, xor g.2 f.2)
  inv := id
  src_ident := fun _ => rfl
  tgt_ident := fun _ => rfl
  src_comp := fun _ _ h => h
  tgt_comp := fun _ _ _ => rfl
  ident_comp := fun f => by simp
  comp_ident := fun f => by simp
  assoc := fun h g f _ _ => by simp
  src_inv := fun _ => rfl
  tgt_inv := fun _ => rfl
  inv_comp := fun f => by simp
  comp_inv := fun f => by simp
  continuous_src := continuous_fst
  continuous_tgt := continuous_fst
  continuous_ident := continuous_id.prodMk continuous_const
  continuous_inv := continuous_id
  continuousOn_comp := by
    apply Continuous.continuousOn
    refine (continuous_fst.comp continuous_fst).prodMk ?_
    have : Continuous (fun p : Bool × Bool => xor p.1 p.2) := continuous_of_discreteTopology
    exact this.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))

/-- The fibre of the subgroupoid is all of Z/2 over the origin and trivial elsewhere. -/
def N0 : TDNormalSubgroupoid G0 where
  carrier := {m | m.2 = false ∨ m.1 = 0}
  ident_mem := fun _ => Or.inl rfl
  comp_mem := fun m n hm hn h => by
    simp only [G0, Set.mem_setOf_eq] at *
    rcases hm with hm | hm
    · rcases hn with hn | hn
      · left; simp [hm, hn]
      · right; rw [h, hn]
    · right; exact hm
  inv_mem := fun _ h => h
  totallyDisconnected := fun _ _ => rfl
  normal := fun g n hn h => by
    simp only [G0, Set.mem_setOf_eq, id] at *
    rcases hn with hn | hn
    · left; cases g.2 <;> simp [hn]
    · right; rw [← h, hn]

noncomputable def F (m : ℝ × Bool) : Bool := m.2 && decide (m.1 ≠ 0)

theorem F_resp (g h : ℝ × Bool) (r : cosetRel G0 N0 g h) : F g = F h := by
  obtain ⟨n, hn, ht, rfl⟩ := r
  simp only [G0, N0, Set.mem_setOf_eq] at hn ht
  rcases hn with hn | hn
  · simp [F, G0, hn]
  · simp [F, G0, ← ht, hn]

end OMA.S14E

open OMA.S14E in
theorem OMA.solution : type_of% @OMA.S_mo_47118.main := by
  refine ⟨ℝ, ℝ × Bool, inferInstance, inferInstance, G0, N0, ?_⟩
  intro hopen
  have hU : IsOpen {m : ℝ × Bool | m.2 = false} :=
    (isOpen_discrete {false}).preimage continuous_snd
  have h1 := hopen _ hU
  have h2 : IsOpen (Quot.mk (cosetRel G0 N0) ⁻¹' (Quot.mk (cosetRel G0 N0) '' {m | m.2 = false})) :=
    h1
  have h3 : IsOpen ((fun x : ℝ => (x, true)) ⁻¹'
      (Quot.mk (cosetRel G0 N0) ⁻¹' (Quot.mk (cosetRel G0 N0) '' {m | m.2 = false}))) :=
    h2.preimage (continuous_id.prodMk continuous_const)
  have h0 : (0 : ℝ) ∈ (fun x : ℝ => (x, true)) ⁻¹'
      (Quot.mk (cosetRel G0 N0) ⁻¹' (Quot.mk (cosetRel G0 N0) '' {m | m.2 = false})) := by
    refine ⟨((0 : ℝ), false), rfl, ?_⟩
    apply Quot.sound
    exact ⟨((0 : ℝ), true), Or.inr rfl, rfl, by simp [G0]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h3 0 h0
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  obtain ⟨g, hg, hq⟩ := hball hmem
  have hF := congrArg (Quot.lift F F_resp) hq
  simp only [Quot.lift_mk] at hF
  simp only [Set.mem_setOf_eq] at hg
  have hne : ε / 2 ≠ 0 := by positivity
  simp [F, hg, hne] at hF
