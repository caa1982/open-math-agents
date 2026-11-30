import OMAStatements.S_mo_504769
import Mathlib

open OMA.S_mo_504769

theorem OMA.solution : type_of% @OMA.S_mo_504769.main := by
  intro G _ A B
  constructor
  · intro h
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_inf] at hg
    have := @h (⟨g, hg.1⟩, 1) (1, ⟨g, hg.2⟩) (by simp)
    have h1 := congrArg (fun p => (p.1 : G)) this
    simpa using h1
  · intro h p q hpq
    simp only at hpq
    have hmem : (q.1 : G)⁻¹ * p.1 = q.2 * (p.2 : G)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hpq]
      group
    have hA : (q.1 : G)⁻¹ * p.1 ∈ A := A.mul_mem (A.inv_mem q.1.2) p.1.2
    have hB : (q.1 : G)⁻¹ * p.1 ∈ B := hmem ▸ B.mul_mem q.2.2 (B.inv_mem p.2.2)
    have h1 : (q.1 : G)⁻¹ * p.1 = 1 := by
      have : (q.1 : G)⁻¹ * p.1 ∈ A ⊓ B := Subgroup.mem_inf.mpr ⟨hA, hB⟩
      rw [h] at this
      exact (Subgroup.mem_bot.mp this)
    have e1 : (p.1 : G) = q.1 := by
      rw [inv_mul_eq_one] at h1
      exact h1.symm
    have e2 : (p.2 : G) = q.2 := by
      rw [e1] at hpq
      exact mul_left_cancel hpq
    exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)
