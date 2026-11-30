import OMAStatements.S_mo_114530
import Mathlib

open OMA.S_mo_114530

theorem OMA.solution : type_of% @OMA.S_mo_114530.main := by
  intro n hn m S h
  let e : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  have he : e ∈ AbsSumOne n := by
    show ∑ i, |e i| = 1
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n) (fun b _ hb => by simp [e, hb]) (by simp)]
    simp [e]
  have hne : -e ∈ AbsSumOne n := by
    show ∑ i, |(-e) i| = 1
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n) (fun b _ hb => by simp [e, hb]) (by simp)]
    simp [e]
  rw [← h] at he hne
  obtain ⟨y1, h1A, h1E⟩ := he
  obtain ⟨y2, h2A, h2E⟩ := hne
  have h0 : (0 : Fin n → ℝ) ∈ S.feasibleX := by
    refine ⟨(1 / 2 : ℝ) • (y1 + y2), ?_, ?_⟩
    · intro i
      have a1 := h1A i
      have a2 := h2A i
      simp only [Matrix.mulVec_zero, Pi.zero_apply, zero_add, Matrix.mulVec_smul,
        Matrix.mulVec_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec_neg,
        Pi.neg_apply] at a1 a2 ⊢
      linarith
    · intro j
      have a1 := h1E j
      have a2 := h2E j
      simp only [Matrix.mulVec_zero, Pi.zero_apply, zero_add, Matrix.mulVec_smul,
        Matrix.mulVec_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec_neg,
        Pi.neg_apply] at a1 a2 ⊢
      linarith
  rw [h] at h0
  have : ∑ i : Fin n, |(0 : Fin n → ℝ) i| = 1 := h0
  simp at this
