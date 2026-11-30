import OMAStatements.S_mo_90597
import Mathlib

open OMA.S_mo_90597

theorem OMA.solution : type_of% @OMA.S_mo_90597.main := by
  have hobj : objective = fun x => 6 * x ^ 4 + 2 := by
    funext x; simp only [objective, divergence]; ring
  have h1 : StrictConvexOn ℝ Set.univ (fun x : ℝ => x ^ 4) :=
    Even.strictConvexOn_pow (by decide) (by norm_num)
  have hd1 : ∀ x : ℝ, HasDerivAt objective (24 * x ^ 3) x := by
    intro x; rw [hobj]
    exact (((hasDerivAt_pow 4 x).const_mul (6:ℝ)).add_const (2:ℝ)).congr_deriv (by norm_num <;> ring)
  have hD : deriv objective = fun x => 24 * x ^ 3 := by
    funext x; exact (hd1 x).deriv
  have hd2 : HasDerivAt (fun x : ℝ => 24 * x ^ 3) (72 * (0:ℝ) ^ 2) 0 :=
    ((hasDerivAt_pow 3 (0:ℝ)).const_mul (24:ℝ)).congr_deriv (by norm_num)
  refine ⟨h1, ?_, fun x hx => ?_, by norm_num [divergence], by norm_num [divergence], ?_, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    have := h1.2 (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab
    simp only [smul_eq_mul] at this ⊢
    rw [hobj]
    have e : a * (6 * x ^ 4 + 2) + b * (6 * y ^ 4 + 2) = 6 * (a * x ^ 4 + b * y ^ 4) + 2 * (a + b) := by
      ring
    rw [e, hab]
    linarith
  · rw [hobj]
    have : 0 < x ^ 4 := by positivity
    simp only
    linarith
  · rw [hD, hd2.deriv]; norm_num
  · intro r m hr hm h
    obtain ⟨_, h2⟩ := h
    set ε : ℝ := min (r / 2) (min (m / 24) (1 / 2)) with hε
    have e0 : 0 < ε := by positivity
    have e1 : ε ≤ r / 2 := min_le_left _ _
    have e2 : ε ≤ m / 24 := (min_le_right _ _).trans (min_le_left _ _)
    have e3 : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hx : ε ∈ Set.Ioo (-r) r := ⟨by linarith, by linarith⟩
    have hy : -ε ∈ Set.Ioo (-r) r := ⟨by linarith, by linarith⟩
    have := h2 hx hy (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rw [hobj] at this
    simp only [smul_eq_mul, Real.norm_eq_abs] at this
    rw [show ε - -ε = 2 * ε by ring, abs_of_pos (by linarith)] at this
    have hq : ε ^ 2 ≤ ε / 2 := by nlinarith
    ring_nf at this
    have hε2 : 0 < ε ^ 2 := by positivity
    have h3 : ε ^ 2 ≤ m / 48 := by linarith
    have h4 : ε ^ 2 * ε ^ 2 ≤ ε ^ 2 * (m / 48) := mul_le_mul_of_nonneg_left h3 hε2.le
    nlinarith
