import OMAStatements.S_mo_396878
import Mathlib

open OMA.S_mo_396878

theorem OMA.solution : type_of% @OMA.S_mo_396878.main := by
  refine ⟨fun x y => ?_, fun a b c d => ?_⟩
  · ext <;> simp [qmul] <;> ring
  · rw [Quaternion.ext_iff]
    simp [examplePoly, qmul, cplx, qi, qj, qk]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have h1' : -c - (c * a + -(d * b)) + -a + 0 = (0 : ℝ) := h1
      have h2' : d - (c * b + d * a) + -b + 0 = (0 : ℝ) := h2
      have h3' : (0 : ℝ) - 0 + 0 + b = 0 := h3
      have h4' : (0 : ℝ) - 0 + 0 + a = 0 := h4
      have hb : b = 0 := by linarith
      have ha : a = 0 := by linarith
      subst ha hb
      refine ⟨rfl, rfl, by linarith, by linarith⟩
    · rintro ⟨ha, hb, hc, hd⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · show -c - (c * a + -(d * b)) + -a + 0 = (0 : ℝ)
        rw [ha, hb, hc, hd]; ring
      · show d - (c * b + d * a) + -b + 0 = (0 : ℝ)
        rw [ha, hb, hc, hd]; ring
      · show (0 : ℝ) - 0 + 0 + b = 0
        rw [hb]; ring
      · show (0 : ℝ) - 0 + 0 + a = 0
        rw [ha]; ring
