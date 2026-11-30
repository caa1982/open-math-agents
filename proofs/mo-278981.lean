import OMAStatements.S_mo_278981
import Mathlib

open OMA.S_mo_278981

theorem OMA.solution : type_of% @OMA.S_mo_278981.main := by
  intro m H hH
  have him : H.det.im = 0 := by
    rw [hH.det_eq_prod_eigenvalues]
    have h := Complex.ofReal_im (∏ i, hH.eigenvalues i)
    push_cast at h
    simpa using h
  refine ⟨him, ?_⟩
  let f : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ := (Algebra.leftMulMatrix Complex.basisOneI).toRingHom
  have hf : ∀ z, f z = !![z.re, -z.im; z.im, z.re] := Algebra.leftMulMatrix_complex
  have hR : Hreal H = Matrix.comp (Fin m) (Fin m) (Fin 2) (Fin 2) ℝ (H.map f) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    show Hreal H (i, a) (j, b) = f (H i j) a b
    rw [hf]
    fin_cases a <;> fin_cases b <;> simp [Hreal]
  rw [hR, ← Matrix.det_det, hf, Matrix.det_fin_two_of, him]
  ring
