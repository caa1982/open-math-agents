import OMAStatements.S_mo_202036
import Mathlib

open OMA.S_mo_202036

theorem OMA.solution : type_of% @OMA.S_mo_202036.main := by
  have hrec : ∀ n, P (n+2) = (Polynomial.X + 2) * P (n+1) - P n := by
    intro n
    simp only [P, walks]
    ring
  have h0 : P 0 = 1 := by simp [P, walks]
  have h1 : P 1 = Polynomial.X + 2 := by simp [P, walks]; ring
  have hev : ∀ n, (P n).eval 0 = (n : ℤ) + 1 ∧ (P (n+1)).eval 0 = (n : ℤ) + 2 := by
    intro n
    induction n with
    | zero => simp [h0, h1]
    | succ n ih =>
      refine ⟨by push_cast; linarith [ih.2], ?_⟩
      rw [hrec, Polynomial.eval_sub, Polynomial.eval_mul, ih.1, ih.2]
      simp
      push_cast
      ring
  have hcomp : ∀ n, (∃ f : R, P n = f.comp (P 1)) ∧ (∃ g : R, P (n+1) = g.comp (P 1)) := by
    intro n
    induction n with
    | zero => exact ⟨⟨1, by simp [h0]⟩, ⟨Polynomial.X, by simp⟩⟩
    | succ n ih =>
      obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := ih
      refine ⟨⟨g, hg⟩, ⟨Polynomial.X * g - f, ?_⟩⟩
      rw [hrec, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp, ← hf, ← hg, h1]
  refine ⟨h0, h1, fun n => ⟨?_, (hcomp n).1, ?_⟩, ?_⟩
  · intro h
    have := (hev n).1
    rw [h, Polynomial.eval_zero] at this
    omega
  · induction n with
    | zero =>
      rw [hrec 0, h0, h1]; ring
    | succ n ih =>
      have e1 := hrec (n+1)
      have e3 := hrec n
      linear_combination P (n+1) * e1 + ih - P (n+2) * e3
  · rintro ⟨q, hq⟩
    have := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0:ℤ))) hq
    simp at this
