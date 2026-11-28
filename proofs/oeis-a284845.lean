import OMAStatements.S_oeis_a284845
import Mathlib

open OMA.S_oeis_a284845

theorem avoids_mul (n : ℕ) (p : Equiv.Perm (Fin (n + 4))) (j : Fin (n + 4)) :
    avoids n (p * Equiv.addRight j) = avoids n p := by
  unfold avoids
  apply decide_eq_decide.mpr
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_addRight]
  constructor
  · intro h i
    have := h (i - j)
    rwa [sub_add_cancel, show i - j + 1 + j = i + 1 by abel] at this
  · intro h i
    rw [show i + 1 + j = i + j + 1 by abel]
    exact h (i + j)

def e (n : ℕ) : Allowed n ≃ Fin (n + 4) × Cycle n where
  toFun p := (p.1⁻¹ 0, ⟨p.1 * Equiv.addRight (p.1⁻¹ 0), by rw [avoids_mul]; exact p.2, by simp⟩)
  invFun x := ⟨x.2.1 * Equiv.addRight (-x.1), by rw [avoids_mul]; exact x.2.2.1⟩
  left_inv p := by
    apply Subtype.ext
    simp only [mul_assoc]
    ext i
    simp
  right_inv x := by
    obtain ⟨j, c, hc1, hc2⟩ := x
    have hc : c⁻¹ 0 = 0 := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hc2.symm
    have hj : (c * Equiv.addRight (-j))⁻¹ 0 = j := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      simp [hc2]
    simp only [hj]
    refine Prod.ext rfl (Subtype.ext ?_)
    ext i
    simp

theorem OMA.solution : type_of% @OMA.S_oeis_a284845.main := by
  intro n _
  rw [Fintype.card_congr (e n), Fintype.card_prod, Fintype.card_fin]
