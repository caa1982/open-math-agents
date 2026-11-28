import OMAStatements.S_mo_130208
import Mathlib

open OMA.S_mo_130208

theorem hd0N (N : ℕ) : hammingDist (prefixWord N 0) (prefixWord N (Fin.last N)) = N := by
  unfold hammingDist
  have : (Finset.univ.filter fun k : Fin N => prefixWord N 0 k ≠ prefixWord N (Fin.last N) k) =
      Finset.univ := by
    ext k
    simp [prefixWord]
  rw [this, Finset.card_univ, Fintype.card_fin]

theorem hd01 (N : ℕ) (hN : 0 < N) :
    hammingDist (prefixWord N 0) (prefixWord N ⟨1, by omega⟩) = 1 := by
  unfold hammingDist
  have : (Finset.univ.filter fun k : Fin N => prefixWord N 0 k ≠ prefixWord N ⟨1, by omega⟩ k) =
      {⟨0, hN⟩} := by
    ext k
    simp only [prefixWord, Finset.mem_singleton, Fin.val_zero]
    constructor
    · intro h
      apply Fin.ext
      by_contra hk
      simp at h
      exact hk (by simpa using h)
    · intro h
      subst h
      simp
  rw [this, Finset.card_singleton]

theorem part1 : ∀ (N n : ℕ), 0 < N → ∀ (ε : ℝ), 0 ≤ ε → ε < 1 →
      ∀ (f : (Fin N → ZMod 2) → (Fin n → ZMod 2)) (c : ℝ),
        PreservesChain N n ε f c → (1 - ε) * (N : ℝ) ≤ (1 + ε) * (n : ℝ) := by
  intro N n hN ε he0 he1 f c ⟨hc, h⟩
  have h01 := h 0 ⟨1, by omega⟩
  have h0N := h 0 (Fin.last N)
  rw [hd01 N hN] at h01
  rw [hd0N N] at h0N
  push_cast at h01 h0N
  have hle1 : (hammingDist (f (prefixWord N 0)) (f (prefixWord N ⟨1, by omega⟩)) : ℝ) ≥ 1 := by
    have hpos : (0 : ℝ) < hammingDist (f (prefixWord N 0)) (f (prefixWord N ⟨1, by omega⟩)) := by
      by_contra hneg
      push Not at hneg
      have : c * (hammingDist (f (prefixWord N 0)) (f (prefixWord N ⟨1, by omega⟩)) : ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hc.le hneg
      linarith [h01.1]
    have : (1 : ℕ) ≤ hammingDist (f (prefixWord N 0)) (f (prefixWord N ⟨1, by omega⟩)) := by
      exact_mod_cast hpos
    exact_mod_cast this
  have hcle : c ≤ 1 + ε := by nlinarith [h01.2]
  have hdn : (hammingDist (f (prefixWord N 0)) (f (prefixWord N (Fin.last N))) : ℝ) ≤ n := by
    have := hammingDist_le_card_fintype (x := f (prefixWord N 0)) (y := f (prefixWord N (Fin.last N)))
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [h0N.1]

theorem OMA.solution : type_of% @OMA.S_mo_130208.main := by
  refine ⟨part1, ?_⟩
  intro C hC
  set M : ℕ := ⌈6 * C⌉₊ + 2 with hM
  have hMC : 6 * C + 2 ≤ (M : ℝ) := by
    rw [hM]; push_cast
    linarith [Nat.le_ceil (6 * C)]
  have hM2 : 2 ≤ M := by omega
  refine ⟨M ^ 2 - 1, by
    have : 4 ≤ M ^ 2 := by nlinarith
    omega, ?_⟩
  intro n hn ⟨f, c, hf⟩
  have h4 : 4 ≤ M ^ 2 := by nlinarith
  have h1 := part1 (M ^ 2 - 1) n (by omega) (1 / 2) (by norm_num) (by norm_num) f c hf
  have hcast : ((M ^ 2 - 1 : ℕ) : ℝ) = (M : ℝ) ^ 2 - 1 := by
    have : 1 ≤ M ^ 2 := by nlinarith
    push_cast [Nat.cast_sub this]
    ring
  rw [hcast] at h1 hn
  have hlog : Real.log ((M : ℝ) ^ 2 - 1 + 1) ≤ 2 * ((M : ℝ) - 1) := by
    rw [show (M : ℝ) ^ 2 - 1 + 1 = (M : ℝ) ^ 2 by ring, Real.log_pow]
    have hMpos : (0 : ℝ) < M := by positivity
    have := Real.log_le_sub_one_of_pos hMpos
    push_cast
    linarith
  have hn2 : (n : ℝ) ≤ C * (2 * ((M : ℝ) - 1)) := le_trans hn (mul_le_mul_of_nonneg_left hlog hC.le)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    linarith
  nlinarith
