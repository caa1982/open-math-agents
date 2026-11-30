import OMAStatements.S_mo_248770
import Mathlib

open OMA.S_mo_248770

theorem OMA.solution : type_of% @OMA.S_mo_248770.main := by
  refine ⟨?_, ?_⟩
  · intro c p hp q hq s t hs ht hst
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at *
    constructor
    · have hc : c = s * c + t * c := by rw [← add_mul, hst, one_mul]
      linarith [mul_le_mul_of_nonneg_left hp.1 hs, mul_le_mul_of_nonneg_left hq.1 ht]
    · rw [hp.2, hq.2]; ring
  · intro l hl
    exact ⟨by positivity, by ring⟩
