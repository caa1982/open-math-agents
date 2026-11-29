import OMAStatements.S_mo_296521
import Mathlib

open OMA.S_mo_296521

theorem OMA.solution : type_of% @OMA.S_mo_296521.main := by
  intro R _ a ha
  constructor
  · intro H
    let J : Ideal R :=
      { carrier := {x | a ∉ Ideal.span {x}}
        add_mem' := by
          intro x y hx hy hxy
          simp only [Set.mem_setOf_eq] at hx hy hxy
          rw [Ideal.mem_span_singleton'] at hxy
          obtain ⟨r, hr⟩ := hxy
          obtain ⟨s, hs⟩ := H (r * x) (r * y) (by rw [← hr]; ring)
          rcases hs with hs | hs
          · apply hx
            rw [Ideal.mem_span_singleton']
            exact ⟨s * r, by rw [hs]; ring⟩
          · apply hy
            rw [Ideal.mem_span_singleton']
            exact ⟨s * r, by rw [hs]; ring⟩
        zero_mem' := by
          simp only [Set.mem_setOf_eq, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot]
          exact ha
        smul_mem' := by
          intro c x hx hcx
          simp only [Set.mem_setOf_eq] at hx hcx
          apply hx
          rw [Ideal.mem_span_singleton'] at hcx ⊢
          obtain ⟨r, hr⟩ := hcx
          exact ⟨r * c, by rw [← hr, smul_eq_mul]; ring⟩ }
    have hJmem : ∀ x, x ∈ J ↔ a ∉ Ideal.span {x} := fun x => Iff.rfl
    refine ⟨J, ?_, ?_⟩
    · rw [hJmem]
      intro h
      exact h (Ideal.mem_span_singleton_self a)
    · intro K hK x hx
      rw [hJmem]
      intro h
      apply hK
      exact (Ideal.span_singleton_le_iff_mem K).mpr hx h
  · rintro ⟨J, haJ, hJ⟩ b c hbc
    have key : ∀ d : R, d ∉ J → ∃ r, a = r * d := by
      intro d hd
      by_contra hne
      have : a ∉ Ideal.span {d} := by
        intro h
        rw [Ideal.mem_span_singleton'] at h
        obtain ⟨r, hr⟩ := h
        exact hne ⟨r, hr.symm⟩
      exact hd (hJ _ this (Ideal.mem_span_singleton_self d))
    by_cases hb : b ∈ J
    · by_cases hc : c ∈ J
      · exact absurd (hbc ▸ J.add_mem hb hc) haJ
      · obtain ⟨r, hr⟩ := key c hc
        exact ⟨r, Or.inr hr⟩
    · obtain ⟨r, hr⟩ := key b hb
      exact ⟨r, Or.inl hr⟩
