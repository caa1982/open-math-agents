import OMAStatements.S_mo_155953
import Mathlib

open OMA.S_mo_155953

theorem OMA.solution : type_of% @OMA.S_mo_155953.main := by
  refine ⟨fun m => ?_, ?_⟩
  · rw [Nat.find_eq_iff]
    exact ⟨by omega, fun n hn => by omega⟩
  · have e : (fun m : ℕ => (((m + 1 : ℕ) : ℝ) - m) / Real.sqrt m)
        = fun m : ℕ => (Real.sqrt m)⁻¹ := by
      ext m; push_cast; ring
    rw [e]
    exact tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
