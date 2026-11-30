import OMAStatements.S_mo_177045
import Mathlib

open OMA.S_mo_177045

theorem OMA.solution : type_of% @OMA.S_mo_177045.main := by
  intro m l k A h hh hdep r
  classical
  obtain ⟨g, hg, j0, hj0⟩ := Fintype.not_linearIndependent_iff.mp hdep
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun c => ∑ j, if h j = c then g j else 0, ?_, ?_⟩
  · intro hv
    have := congrFun hv (h j0)
    simp only [Pi.zero_apply] at this
    rw [Finset.sum_eq_single j0] at this
    · simp at this; exact hj0 this
    · intro b _ hb
      rw [if_neg (fun e => hb (hh e))]
    · intro hn; exact absurd (Finset.mem_univ j0) hn
  · funext i
    have hi := congrFun hg (r i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Pi.zero_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hi
    rw [Finset.sum_eq_single (h j)]
    · simp; ring
    · intro c _ hc; simp [Ne.symm hc]
    · intro hn; exact absurd (Finset.mem_univ _) hn
