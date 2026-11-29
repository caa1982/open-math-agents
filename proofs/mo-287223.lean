import OMAStatements.S_mo_287223
import Mathlib

open OMA.S_mo_287223

theorem S8_step (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 4 * a + b ≤ 1)
    (v : ℤ × ℤ → ℝ) (hv : ∀ p, 0 ≤ v p ∧ v p ≤ 1) (p : ℤ × ℤ) :
    0 ≤ fkppStep a b v p ∧ fkppStep a b v p ≤ 1 := by
  unfold fkppStep
  obtain ⟨h0, h1⟩ := hv p
  obtain ⟨n1, m1⟩ := hv (p.1 + 1, p.2)
  obtain ⟨n2, m2⟩ := hv (p.1 - 1, p.2)
  obtain ⟨n3, m3⟩ := hv (p.1, p.2 + 1)
  obtain ⟨n4, m4⟩ := hv (p.1, p.2 - 1)
  have hc : 0 ≤ 1 - 4 * a - b * v p := by nlinarith
  constructor
  · have : 0 ≤ (1 - 4 * a) * v p := mul_nonneg (by linarith) h0
    have : 0 ≤ b * v p * (1 - v p) := mul_nonneg (mul_nonneg hb h0) (by linarith)
    have : 0 ≤ a * (v (p.1 + 1, p.2) + v (p.1 - 1, p.2) + v (p.1, p.2 + 1) + v (p.1, p.2 - 1)) :=
      mul_nonneg ha (by linarith)
    linarith
  · have : a * (v (p.1 + 1, p.2) + v (p.1 - 1, p.2) + v (p.1, p.2 + 1) + v (p.1, p.2 - 1)) ≤ 4 * a := by
      nlinarith
    have : 0 ≤ (1 - v p) * (1 - 4 * a - b * v p) := mul_nonneg (by linarith) hc
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_287223.main := by
  intro a b ha hb hab u hu n
  induction n with
  | zero => simpa using hu
  | succ k ih =>
    intro p
    rw [Function.iterate_succ_apply']
    exact S8_step a b ha hb hab _ ih p
