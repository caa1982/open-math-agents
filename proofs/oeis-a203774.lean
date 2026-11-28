import OMAStatements.S_oeis_a203774
import Mathlib

open OMA.S_oeis_a203774
open Complex

theorem Gshift (z : ℂ) (hz : ∀ j : ℕ, z + j ≠ 0) (k : ℕ) :
    Gamma (z + k) = Gamma z * ∏ j ∈ Finset.range k, (z + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, show z + ((k + 1 : ℕ) : ℂ) = (z + k) + 1 by push_cast; ring,
      Gamma_add_one _ (hz k), ih]
    ring

theorem nz (n : ℕ) (hn : 1 ≤ n) (s : ℂ) (hs : s = 1 ∨ s = -1) (j : ℕ) :
    s * I * (n : ℂ) + j ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  rcases hs with rfl | rfl <;> simp at this <;> omega

theorem Gprod (n : ℕ) (hn : 1 ≤ n) :
    Gamma ((1 - I) * (n : ℂ)) * Gamma ((1 + I) * (n : ℂ)) * sinh ((n : ℂ) * (Real.pi : ℂ)) /
      (Real.pi : ℂ) = (∏ k ∈ Finset.range n, ((k : ℂ) ^ 2 + (n : ℂ) ^ 2)) / n := by
  have h1 := Gshift (-1 * I * n) (nz n hn (-1) (Or.inr rfl)) n
  have h2 := Gshift (1 * I * n) (nz n hn 1 (Or.inl rfl)) n
  rw [show -1 * I * (n : ℂ) + n = (1 - I) * n by ring] at h1
  rw [show 1 * I * (n : ℂ) + n = (1 + I) * n by ring] at h2
  rw [h1, h2]
  have hrefl := Gamma_mul_Gamma_one_sub (1 * I * n)
  have hG1 : Gamma (1 - 1 * I * n) = (-1 * I * n) * Gamma (-1 * I * n) := by
    rw [show (1 : ℂ) - 1 * I * n = -1 * I * n + 1 by ring, Gamma_add_one]
    exact nz n hn (-1) (Or.inr rfl) 0 |> fun h => by simpa using h
  rw [hG1] at hrefl
  have hsin : sin ((Real.pi : ℂ) * (1 * I * n)) = sinh ((n : ℂ) * Real.pi) * I := by
    rw [show (Real.pi : ℂ) * (1 * I * n) = ((n : ℂ) * Real.pi) * I by ring, sin_mul_I]
  rw [hsin] at hrefl
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsh : sinh ((n : ℂ) * Real.pi) ≠ 0 := by
    rw [show (n : ℂ) * Real.pi = ((n * Real.pi : ℝ) : ℂ) by push_cast; ring, ← ofReal_sinh]
    exact_mod_cast (Real.sinh_pos_iff.mpr (by positivity)).ne'
  have hprod : (∏ j ∈ Finset.range n, (-1 * I * n + j)) * ∏ j ∈ Finset.range n, (1 * I * n + j) =
      ∏ k ∈ Finset.range n, ((k : ℂ) ^ 2 + (n : ℂ) ^ 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    ring_nf; rw [I_sq]; ring
  have key : Gamma (-1 * I * n) * Gamma (1 * I * n) = (Real.pi : ℂ) / (n * sinh ((n : ℂ) * Real.pi)) := by
    field_simp
    have := hrefl
    field_simp at this
    simp only [I_sq] at this
    linear_combination this
  calc Gamma (-1 * I * n) * (∏ j ∈ Finset.range n, (-1 * I * n + j)) *
        (Gamma (1 * I * n) * ∏ j ∈ Finset.range n, (1 * I * n + j)) * sinh ((n : ℂ) * Real.pi) /
        (Real.pi : ℂ)
      = (Gamma (-1 * I * n) * Gamma (1 * I * n)) * ((∏ j ∈ Finset.range n, (-1 * I * n + j)) *
          ∏ j ∈ Finset.range n, (1 * I * n + j)) * sinh ((n : ℂ) * Real.pi) / (Real.pi : ℂ) := by ring
    _ = _ := by
      rw [key, hprod]
      have hsh' : sinh ((Real.pi : ℂ) * n) ≠ 0 := by rwa [mul_comm]
      field_simp

theorem vstep (m : ℕ) (hm : 1 ≤ m) :
    v (m + 1) = v m * ∏ j ∈ Finset.Icc 1 m, ((j / 2) ^ 2 + ((m + 1) / 2) ^ 2) := by
  unfold v
  rw [Finset.prod_Icc_succ_top (by omega), Nat.add_sub_cancel]

theorem vpos (m : ℕ) : 0 < v m := by
  unfold v
  apply Finset.prod_pos
  intro k hk
  apply Finset.prod_pos
  intro j _
  have : 1 ≤ k / 2 := by simp only [Finset.mem_Icc] at hk; omega
  positivity

theorem pairing (n : ℕ) (m : ℕ) :
    (0 ^ 2 + n ^ 2) * ∏ j ∈ Finset.Icc 1 (2 * m + 1), ((j / 2) ^ 2 + n ^ 2) =
      (∏ i ∈ Finset.range (m + 1), (i ^ 2 + n ^ 2)) ^ 2 := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, Finset.prod_Icc_succ_top (by omega),
      Finset.prod_Icc_succ_top (by omega), Finset.prod_range_succ,
      show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega]
    calc (0 ^ 2 + n ^ 2) * ((∏ j ∈ Finset.Icc 1 (2 * m + 1), ((j / 2) ^ 2 + n ^ 2)) *
          ((m + 1) ^ 2 + n ^ 2) * ((m + 1) ^ 2 + n ^ 2))
        = ((0 ^ 2 + n ^ 2) * ∏ j ∈ Finset.Icc 1 (2 * m + 1), ((j / 2) ^ 2 + n ^ 2)) *
          ((m + 1) ^ 2 + n ^ 2) ^ 2 := by ring
      _ = _ := by rw [ih]; ring

theorem aval (n : ℕ) (hn : 1 ≤ n) :
    a n = ((∏ k ∈ Finset.range n, (k ^ 2 + n ^ 2) : ℕ) : ℝ) / n := by
  unfold a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hs := vstep (2 * m + 1) (by omega)
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, show (2 * (m + 1)) / 2 = m + 1 by omega] at hs
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, hs]
  have hp := pairing (m + 1) m
  have hv : (0 : ℝ) < v (2 * m + 1) := by exact_mod_cast vpos _
  set Q := ∏ j ∈ Finset.Icc 1 (2 * m + 1), ((j / 2) ^ 2 + (m + 1) ^ 2) with hQ
  set R := ∏ i ∈ Finset.range (m + 1), (i ^ 2 + (m + 1) ^ 2) with hR
  have hQR : ((m + 1 : ℕ) : ℝ) ^ 2 * (Q : ℝ) = (R : ℝ) ^ 2 := by
    have : ((0 ^ 2 + (m + 1) ^ 2) * Q : ℕ) = (R ^ 2 : ℕ) := hp
    exact_mod_cast (by simpa using this)
  push_cast
  rw [mul_div_cancel_left₀ _ hv.ne']
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hQ' : (Q : ℝ) = ((R : ℝ) / ((m : ℝ) + 1)) ^ 2 := by
    rw [div_pow]; field_simp; push_cast at hQR; linarith
  rw [hQ', Real.sqrt_sq (by positivity)]

theorem OMA.solution : type_of% @OMA.S_oeis_a203774.main := by
  intro n hn
  rw [Gprod n hn, aval n hn]
  push_cast
  rfl
