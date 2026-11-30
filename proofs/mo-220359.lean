import OMAStatements.S_mo_220359
import Mathlib

open OMA.S_mo_220359

theorem OMA.solution : type_of% @OMA.S_mo_220359.main := by
  refine ⟨fun u v h => ?_, fun u τ hu hτ => ?_⟩
  · have hu : u ≠ 0 := by rintro rfl; simp at h
    have hn : 0 < Complex.normSq u := Complex.normSq_pos.2 hu
    refine ⟨hu, ?_, by field_simp⟩
    have e : (v / u).im = (u.re * v.im - u.im * v.re) / Complex.normSq u := by
      rw [Complex.div_im]; ring
    rw [e]
    exact div_pos h hn
  · refine ⟨?_, by field_simp⟩
    have hn : 0 < Complex.normSq u := Complex.normSq_pos.2 hu
    rw [Complex.normSq_apply] at hn
    have e : u.re * (u * τ).im - u.im * (u * τ).re = (u.re * u.re + u.im * u.im) * τ.im := by
      simp only [Complex.mul_im, Complex.mul_re]; ring
    rw [e]
    exact mul_pos hn hτ
