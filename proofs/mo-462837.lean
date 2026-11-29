import OMAStatements.S_mo_462837
import Mathlib

open OMA.S_mo_462837

theorem OMA.solution : type_of% @OMA.S_mo_462837.main := by
  intro t ht
  have key : ∀ x y : ℂ, (x + t * y) ^ 2 - y * coordinate t (x, y) = x ^ 2 - t ^ 2 * y ^ 2 - y := by
    intro x y; simp only [coordinate]; ring
  have hc : ∀ x y : ℂ, coordinate t (x, y) = 1 + 2 * t * (x + t * y) := by
    intro x y; simp only [coordinate]; ring
  have h2t : (2 : ℂ) * t ≠ 0 := mul_ne_zero two_ne_zero ht
  refine ⟨fun ⟨x, y⟩ hp h0 => ?_, fun z hz => ?_⟩
  · have e := key x y
    rw [h0] at e
    simp only [fiberEquation] at hp
    have h1 : (x + t * y) ^ 2 = 0 := by linear_combination e + hp
    have hu : x + t * y = 0 := pow_eq_zero_iff two_ne_zero |>.mp h1
    rw [hc, hu] at h0
    simp at h0
  · set u := (z - 1) / (2 * t) with hu_def
    have hz1 : 1 + 2 * t * u = z := by rw [hu_def]; field_simp; ring
    have hy : u ^ 2 / z * z = u ^ 2 := div_mul_cancel₀ _ hz
    refine ⟨(u - t * (u ^ 2 / z), u ^ 2 / z), ⟨?_, ?_⟩, ?_⟩
    · simp only [fiberEquation]
      linear_combination (-1 : ℂ) * hy - (u ^ 2 / z) * hz1
    · simp only [coordinate]
      linear_combination hz1
    · rintro ⟨x, y⟩ ⟨hf, hz'⟩
      have h1 : 1 + 2 * t * (x + t * y) = z := (hc x y).symm.trans hz'
      have hxu : x + t * y = u := mul_left_cancel₀ h2t (by linear_combination h1 - hz1)
      have e := key x y
      rw [hz', hxu] at e
      simp only [fiberEquation] at hf
      have hyz : y = u ^ 2 / z := by
        rw [eq_div_iff hz]
        linear_combination -e - hf
      refine Prod.ext ?_ ?_
      · simp only
        linear_combination hxu - t * hyz
      · exact hyz
