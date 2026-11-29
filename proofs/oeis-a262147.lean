import OMAStatements.S_oeis_a262147
import Mathlib

open OMA.S_oeis_a262147

lemma b2 (m : ℕ) : base (m + 2) = 49 * base m + (if m % 2 = 0 then 864 else 1536) := by
  simp only [base]
  split_ifs <;> omega

lemma b4 (m : ℕ) : base (m + 4) = 50 * base (m + 2) - 49 * base m := by
  have h1 := b2 m
  have h2 := b2 (m + 2)
  have : (m + 2) % 2 = m % 2 := by omega
  rw [this] at h2
  split_ifs at h1 h2 <;> linarith

lemma b1 (m : ℕ) : base (2 * m + 1) = 7 * base (2 * m) + 94 := by
  simp only [base]
  have : 2 * m % 2 = 0 := by omega
  simp only [this, if_true]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a262147.main := by
  intro n
  unfold terms
  have h1 : (n + 12) / 6 = n / 6 + 2 := by omega
  have h1' : (n + 6) / 6 = n / 6 + 1 := by omega
  have h2 : phase (n + 12) = phase n := by
    apply Fin.ext; show (n + 12) % 6 = n % 6; omega
  have h2' : phase (n + 6) = phase n := by
    apply Fin.ext; show (n + 6) % 6 = n % 6; omega
  rw [h1, h2, h1', h2']
  generalize phase n = p
  generalize n / 6 = k
  have e4 : base (2 * (k + 2)) = 50 * base (2 * (k + 1)) - 49 * base (2 * k) := by
    rw [show 2 * (k + 2) = 2 * k + 4 by ring, show 2 * (k + 1) = 2 * k + 2 by ring]
    exact b4 _
  have o0 := b1 k
  have o1 := b1 (k + 1)
  have o2 := b1 (k + 2)
  fin_cases p <;> simp [block] at * <;> omega
