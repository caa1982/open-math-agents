import OMAStatements.S_mo_336907
import Mathlib

open OMA.S_mo_336907

theorem OMA.solution : type_of% @OMA.S_mo_336907.main := by
  intro Ω _ μ s l tr n p hl htr hn hcond hμ
  have hsl : 0 < Real.sqrt l := Real.sqrt_pos.2 hl
  have hsq : Real.sqrt l ^ 2 = l := Real.sq_sqrt hl.le
  have h4 : Real.sqrt (l / 4) = Real.sqrt l / 2 := by
    rw [Real.sqrt_div hl.le, show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ht : Real.sqrt (tr / n) ≤ Real.sqrt l / 2 := by
    rw [← h4]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ hn (by norm_num)]
    linarith
  have key : ∀ ω, Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n) ≤ s ω → l / 16 ≤ s ω ^ 2 := by
    intro ω h
    have h1 : Real.sqrt l / 4 ≤ s ω := by linarith
    have h2 : 0 ≤ Real.sqrt l / 4 := by positivity
    have := mul_le_mul h1 h1 h2 (h2.trans h1)
    nlinarith
  refine ⟨key, le_trans (MeasureTheory.measure_mono ?_) hμ⟩
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  by_contra hc
  push_neg at hc
  exact absurd (key ω hc.le) (not_le.2 hω)
