import OMAStatements.S_mo_366542
import Mathlib

open OMA.S_mo_366542

theorem OMA.solution : type_of% @OMA.S_mo_366542.main := by
  intro 𝕜 _ E _ _ _ x y hy
  dsimp only
  have hy2 : (0 : ℝ) < ‖y‖ ^ 2 := by positivity
  have hb : (inner 𝕜 y y) = ((‖y‖ ^ 2 : ℝ) : 𝕜) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; ring
  have hb0 : (inner 𝕜 y y) ≠ 0 := inner_self_ne_zero.mpr hy
  have key : ‖(inner 𝕜 y x) • y - (inner 𝕜 y y) • x‖ ^ 2
      = ‖y‖ ^ 2 * (‖y‖ ^ 2 * ‖x‖ ^ 2 - ‖inner 𝕜 y x‖ ^ 2) := by
    rw [@norm_sub_sq 𝕜, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hb]
    have h1 : (starRingEnd 𝕜) (inner 𝕜 y x) * (((‖y‖ ^ 2 : ℝ) : 𝕜) * inner 𝕜 y x)
        = (((‖y‖ ^ 2 * ‖inner 𝕜 y x‖ ^ 2 : ℝ)) : 𝕜) := by
      rw [mul_left_comm, RCLike.conj_mul]; push_cast; ring
    rw [h1, RCLike.ofReal_re, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    ring
  refine ⟨?_, by positivity, ?_⟩
  · rw [key]; field_simp; ring
  · rw [div_pos_iff_of_pos_right hy2]
    have hsq : ∀ v : E, 0 < ‖v‖ ^ 2 ↔ v ≠ 0 := fun v =>
      ⟨fun h hv => by simp [hv] at h, fun hv => pow_pos (norm_pos_iff.mpr hv) 2⟩
    rw [hsq]
    constructor
    · rintro h ⟨c, rfl⟩
      apply h
      rw [inner_smul_right, smul_smul, mul_comm, sub_self]
    · intro h hv
      apply h
      refine ⟨(inner 𝕜 y y)⁻¹ * inner 𝕜 y x, ?_⟩
      have : (inner 𝕜 y x) • y = (inner 𝕜 y y) • x := sub_eq_zero.mp hv
      rw [← smul_smul, this, smul_smul, inv_mul_cancel₀ hb0, one_smul]
