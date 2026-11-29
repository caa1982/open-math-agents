import OMAStatements.S_mo_298147
import Mathlib

open OMA.S_mo_298147

theorem OMA.solution : type_of% @OMA.S_mo_298147.main := by
  intro n A k b _
  dsimp only
  set C := fixedPart A k with hC
  set R := rowPart A k with hR
  have hA : A = C + R := by
    ext i j
    simp only [hC, hR, fixedPart, rowPart, Matrix.add_apply]
    split_ifs <;> simp
  have hRR : R * R = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.zero_apply, hR, rowPart]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h1 : i = k ∧ l ≠ k
    · simp [h1.2]
    · simp [h1]
  have hRRX : ∀ X : Mat n, R * (R * X) = 0 := by
    intro X; rw [← Matrix.mul_assoc, hRR, Matrix.zero_mul]
  have hRCR : ∀ i, (R * C * R) i i = 0 := by
    intro i
    simp only [Matrix.mul_apply, hR, rowPart]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hi : i = k
    · subst hi; simp
    · simp [hi]
  have key : A ^ 3 = (C ^ 3 + C ^ 2 * R + C * R * C + R * C ^ 2) + R * C * R := by
    rw [hA, pow_three, pow_three, sq]
    simp only [add_mul, mul_add, Matrix.mul_assoc, hRR, hRRX, Matrix.mul_zero, add_zero]
    abel
  rw [key, funext_iff]
  simp only [Matrix.diag_apply, Matrix.add_apply, hRCR, add_zero]
