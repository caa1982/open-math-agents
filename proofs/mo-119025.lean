import OMAStatements.S_mo_119025
import Mathlib

open OMA.S_mo_119025

namespace OMA.S14G

open Filter Matrix Polynomial

noncomputable def p (t : ℕ) : ℝ := 1 / (2 * ((t : ℝ) + 2) ^ 2)
noncomputable def lam (t : ℕ) : ℝ := 1 - 2 * p t
noncomputable def A (t : ℕ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 - p t, p t; p t, 1 - p t]
noncomputable def d (t : ℕ) : ℝ := ((t : ℝ) + 2) / (2 * ((t : ℝ) + 1))
noncomputable def x (t : ℕ) : Fin 2 → ℝ := ![1 / 2 + d t / 2, 1 / 2 - d t / 2]

theorem p_pos (t : ℕ) : 0 < p t := by unfold p; positivity

theorem p_le (t : ℕ) : p t ≤ 1 / 8 := by
  unfold p
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (2 : ℝ) ≤ (t : ℝ) + 2 := by have := t.cast_nonneg (α := ℝ); linarith
  nlinarith

theorem stoch (t : ℕ) : A t ∈ rowStochastic ℝ (Fin 2) := by
  rw [mem_rowStochastic_iff_sum]
  have h1 := p_pos t
  have h2 := p_le t
  refine ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [A] <;> linarith
  · intro i
    fin_cases i <;> simp [A, Fin.sum_univ_two]

theorem prim (t : ℕ) : ∃ k : ℕ, 0 < k ∧ ∀ i j, 0 < (A t ^ k) i j := by
  refine ⟨1, one_pos, ?_⟩
  have h1 := p_pos t
  have h2 := p_le t
  intro i j
  rw [pow_one]
  fin_cases i <;> fin_cases j <;> simp [A] <;> linarith

theorem sec (t : ℕ) : SecondModulus (A t) (lam t) ∧ lam t < 1 := by
  have h1 := p_pos t
  have h2 := p_le t
  refine ⟨⟨X - C ((lam t : ℝ) : ℂ), ?_, ?_⟩, ?_⟩
  · rw [charpoly_fin_two]
    have htr : (A t).trace = 1 + lam t := by
      simp [A, Matrix.trace_fin_two, lam]; ring
    have hdet : (A t).det = lam t := by
      simp [A, Matrix.det_fin_two, lam]; ring
    rw [htr, hdet]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, map_add, map_one]
    simp only [Complex.coe_algebraMap, Complex.ofReal_add, Complex.ofReal_one, map_add, map_one]
    ring
  · refine ⟨⟨(lam t : ℂ), by simp, ?_⟩, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by unfold lam; linarith)]
    · rintro r ⟨z, hz, rfl⟩
      rw [Polynomial.root_X_sub_C] at hz
      rw [← hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by unfold lam; linarith)]
  · unfold lam; linarith

theorem least : IsLeast (Set.range lam) (3 / 4) := by
  refine ⟨⟨0, by simp [lam, p]; norm_num⟩, ?_⟩
  rintro r ⟨t, rfl⟩
  have : p t ≤ 1 / 8 := p_le t
  unfold lam; linarith

theorem rec (t : ℕ) : x (t + 1) = A t *ᵥ x t := by
  have h0 : ((t : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((t : ℝ) + 2) ≠ 0 := by positivity
  funext i
  fin_cases i <;>
    simp [x, A, d, p, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring

theorem d_ge (t : ℕ) : 1 / 2 ≤ d t := by
  unfold d
  rw [le_div_iff₀ (by positivity)]
  linarith

end OMA.S14G

open OMA.S14G in
theorem OMA.solution : type_of% @OMA.S_mo_119025.main := by
  rintro ⟨rate, hrate, h⟩
  obtain ⟨c, hc⟩ := h 2 A x lam (3 / 4) stoch prim sec least rec
  have hd : (fun t => x t 0 - x t 1) =O[Filter.atTop] rate (3 / 4) := by
    have := (hc 0).sub (hc 1)
    simpa using this
  have ht := hd.trans_tendsto (hrate (3 / 4) ⟨by norm_num, by norm_num⟩)
  obtain ⟨t, hlt⟩ := (ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hx : x t 0 - x t 1 = d t := by simp [x]

  have := d_ge t
  linarith
