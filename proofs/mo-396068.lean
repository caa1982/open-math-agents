import OMAStatements.S_mo_396068
import Mathlib

open OMA.S_mo_396068

theorem OMA.solution : type_of% @OMA.S_mo_396068.main := by
  intro a X C hX hs hC j
  have hb : ∀ i, |a i j * X i| ≤ |a i j| := fun i => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hX i)
  have hs2 : Summable fun i => |a i j * X i| :=
    Summable.of_nonneg_of_le (fun i => abs_nonneg _) hb (hs j)
  calc |∑' i, a i j * X i| ≤ ∑' i, |a i j * X i| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun i => a i j * X i)
          (by simpa [Real.norm_eq_abs] using hs2)
    _ ≤ ∑' i, |a i j| := hs2.tsum_le_tsum hb (hs j)
    _ ≤ C := hC j
