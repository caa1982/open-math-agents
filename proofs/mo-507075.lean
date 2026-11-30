import OMAStatements.S_mo_507075
import Mathlib

open OMA.S_mo_507075

/-- Part one: a proper map is closed, hence strict, so the first isomorphism theorem gives the
homeomorphism. Part two: the map from discrete Bool onto two points of the indiscrete
three-point space Ordering is continuous, has finite fibres and compact preimages (everything is
finite), but the quotient is discrete while the range is indiscrete. -/
theorem OMA.solution : type_of% @OMA.S_mo_507075.main := by
  refine ⟨fun X Y _ _ f hc hp _ => ⟨Homeomorph.quotientKerEquivRange
    (hp.isClosedMap.isStrictMap hc)⟩, ?_⟩
  intro h
  letI : TopologicalSpace Ordering := ⊤
  let f : Bool → Ordering := fun b => if b then Ordering.lt else Ordering.gt
  obtain ⟨e⟩ := h Bool Ordering f continuous_top
    (fun K _ => (Set.toFinite _).isCompact) (fun y => Set.toFinite _)
  have hq : IsOpen ({Quotient.mk _ true} : Set (Quotient (Setoid.ker f))) :=
    isOpen_coinduced.2 (isOpen_discrete _)
  have hopen := e.symm.continuous.isOpen_preimage _ hq
  rw [isOpen_induced_iff] at hopen
  obtain ⟨t, ht, hts⟩ := hopen
  rcases (TopologicalSpace.isOpen_top_iff t).1 ht with h0 | h0
  · subst h0
    have : e (Quotient.mk _ true) ∈ (e.symm) ⁻¹' {Quotient.mk _ true} := by simp
    rw [← hts] at this
    simp at this
  · subst h0
    have : e (Quotient.mk _ false) ∈ (e.symm) ⁻¹' {Quotient.mk _ true} := by
      rw [← hts]; simp
    simp only [Set.mem_preimage, Homeomorph.symm_apply_apply, Set.mem_singleton_iff] at this
    have := Quotient.exact this
    simp [Setoid.ker, f] at this
