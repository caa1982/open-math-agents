import OMAStatements.S_arxiv_2208_10595
import Mathlib

open OMA.S_arxiv_2208_10595

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_10595.main := by
  intro a b c ha hab hbc h hc
  by_contra hlt
  rw [not_lt] at hlt
  have hb : 1 ≤ b := le_trans ha hab
  zify at *
  have h1 : (0:ℤ) ≤ (c - b) * (a * b + 1 - c) := mul_nonneg (by linarith) (by linarith)
  have h2 : (0:ℤ) ≤ (c - b) * (2 * a * b - b - 1) := mul_nonneg (by linarith) (by nlinarith)
  have h3 : (a:ℤ) ^ 2 ≤ a * b ^ 2 := by nlinarith
  have h4 : 3 * (a:ℤ) * b ^ 2 ≤ a ^ 2 + 2 * b ^ 2 := by nlinarith
  have h5 : (a:ℤ) ≤ 1 := by nlinarith
  have h6 : (a:ℤ) = 1 := by linarith
  have h7 : (b:ℤ) ≤ 1 := by nlinarith
  nlinarith
