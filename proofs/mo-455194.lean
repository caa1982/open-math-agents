import OMAStatements.S_mo_455194
import Mathlib

open OMA.S_mo_455194

theorem OMA.solution : type_of% @OMA.S_mo_455194.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_const.prodMk
      (continuous_const.add (Real.continuous_sqrt.comp ((continuous_snd.sub continuous_fst).abs)))
  · simp [field]
  · simp [sol₁, sol₂]
  · simp [sol₁, sol₂]
  · intro t ht
    have hq : Real.sqrt |t + t ^ 2 / 4 - t| = t / 2 := by
      rw [show t + t ^ 2 / 4 - t = (t / 2) ^ 2 by ring, abs_of_nonneg (sq_nonneg _),
        Real.sqrt_sq (by linarith)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show HasDerivAt (fun s => s) 1 t
      exact hasDerivAt_id' t
    · show HasDerivAt (fun s => s) (1 + Real.sqrt |t - t|) t
      simpa using hasDerivAt_id' t
    · show HasDerivAt (fun s => s) 1 t
      exact hasDerivAt_id' t
    · show HasDerivAt (fun s => s + s ^ 2 / 4) (1 + Real.sqrt |t + t ^ 2 / 4 - t|) t
      rw [hq]
      have h : HasDerivAt (fun s => s + s ^ 2 / 4) (1 + ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 4) t :=
        (hasDerivAt_id' t).add ((hasDerivAt_pow 2 t).div_const 4)
      exact h.congr_deriv (by norm_num; try ring)
