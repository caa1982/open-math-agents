import OMAStatements.S_mo_366542
import Mathlib

open OMA.S_mo_366542

theorem OMA.solution : type_of% @OMA.S_mo_366542.main := by
  intro 𝕜 _ E _ _ _ x y hy
  have hN : 0 < ‖y‖ ^ 2 := by positivity
  have hb : (inner 𝕜 y y) = ((‖y‖ ^ 2 : ℝ) : 𝕜) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; ring
  set a : 𝕜 := inner 𝕜 y x with ha
  set N : ℝ := ‖y‖ ^ 2 with hNdef
  have key : ‖a • y - (N : 𝕜) • x‖ ^ 2 = N * (N * ‖x‖ ^ 2 - ‖a‖ ^ 2) := by
    rw [@norm_sub_sq 𝕜, norm_smul, norm_smul, inner_smul_left, inner_smul_right, ← ha]
    have h1 : (starRingEnd 𝕜) a * ((N : 𝕜) * a) = ((N * ‖a‖ ^ 2 : ℝ) : 𝕜) := by
      rw [mul_left_comm, RCLike.conj_mul]
      push_cast
      ring
    rw [h1, RCLike.ofReal_re, RCLike.norm_ofReal, abs_of_pos hN]
    ring
  intro gap
  have hgap : gap = N * ‖x‖ ^ 2 - ‖a‖ ^ 2 := by
    show ‖a • y - inner 𝕜 y y • x‖ ^ 2 / ‖y‖ ^ 2 = _
    rw [hb, key]
    field_simp
    rw [← hNdef]
    ring
  have hzero : a • y - (N : 𝕜) • x = 0 ↔ ∃ c : 𝕜, x = c • y := by
    have hN' : (N : 𝕜) ≠ 0 := by exact_mod_cast hN.ne'
    constructor
    · intro h
      refine ⟨a / N, ?_⟩
      have : (N : 𝕜) • x = a • y := (sub_eq_zero.1 h).symm
      calc x = (N : 𝕜)⁻¹ • ((N : 𝕜) • x) := by rw [smul_smul, inv_mul_cancel₀ hN', one_smul]
        _ = (a / N) • y := by rw [this, smul_smul, div_eq_inv_mul]
    · rintro ⟨c, rfl⟩
      rw [ha, inner_smul_right, hb, smul_smul, mul_comm, sub_self]
  refine ⟨by rw [hgap]; ring, ?_, ?_⟩
  · show 0 ≤ ‖a • y - inner 𝕜 y y • x‖ ^ 2 / ‖y‖ ^ 2
    positivity
  · rw [← hzero]
    show 0 < ‖a • y - inner 𝕜 y y • x‖ ^ 2 / ‖y‖ ^ 2 ↔ _
    rw [hb, div_pos_iff_of_pos_right hN]
    constructor
    · intro h h0
      rw [h0] at h
      simp at h
    · intro h
      have := norm_pos_iff.2 h
      positivity
