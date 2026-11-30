import OMAStatements.S_mo_260502
import Mathlib

open OMA.S_mo_260502

theorem OMA.solution : type_of% @OMA.S_mo_260502.main := by
  intro c hc
  have key : ∀ x : ℝ, ‖∑' n : ℤ, c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖
      ≤ ∑' n : ℤ, ‖c n‖ := by
    intro x
    have hn : ∀ n : ℤ, ‖c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖
        = ‖c n‖ := by
      intro n; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hs : Summable (fun n : ℤ =>
        ‖c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖) := by
      simpa only [hn] using hc
    calc _ ≤ ∑' n : ℤ, ‖c n * Complex.exp (((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ :=
          norm_tsum_le_tsum_norm hs
      _ = ∑' n : ℤ, ‖c n‖ := tsum_congr hn
  refine ⟨key, fun f hf => hf.mono fun x hx => ?_⟩
  rw [hx]; exact key x
