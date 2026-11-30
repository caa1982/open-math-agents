import OMAStatements.S_mo_295032
import Mathlib

open OMA.S_mo_295032

namespace M4_295032

open Complex

/-- The action used for the counterexample. -/
noncomputable def act (t : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (exp t * p.1, exp ((Real.sqrt 2 : ℂ) * t) * p.2)

lemma isHol : IsHolAction {p : ℂ × ℂ | p.1 ≠ 0 ∧ p.2 ≠ 0} act := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _
    simp [act]
  · intro s t x _
    simp only [act, mul_add, Complex.exp_add]
    ext <;> simp <;> ring
  · intro t x hx
    exact ⟨mul_ne_zero (Complex.exp_ne_zero _) hx.1, mul_ne_zero (Complex.exp_ne_zero _) hx.2⟩
  · apply Differentiable.differentiableOn
    unfold act
    fun_prop

lemma isOpenU : IsOpen {p : ℂ × ℂ | p.1 ≠ 0 ∧ p.2 ≠ 0} :=
  (isOpen_ne_fun continuous_fst continuous_const).inter (isOpen_ne_fun continuous_snd continuous_const)

lemma dense_aux (δ : ℝ) (hδ : 0 < δ) : ∃ m n : ℤ, |(m : ℝ) * Real.sqrt 2 + n - 1 / 2| < δ := by
  have hd : Dense (AddSubgroup.closure {Real.sqrt 2, (1 : ℝ)} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using irrational_sqrt_two)
  obtain ⟨x, hx2, hx1⟩ := hd.exists_mem_open Metric.isOpen_ball ⟨1 / 2, Metric.mem_ball_self hδ⟩
  obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.mp hx2
  refine ⟨m, n, ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hx1
  simpa [zsmul_eq_mul] using hx1

lemma mem_closure_flip (a b : ℂ) (hb : b ≠ 0) : (a, -b) ∈ closure (orbit act (a, b)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  obtain ⟨m, n, hmn⟩ := dense_aux (ε / (2 * Real.pi * ‖b‖ + 1)) (by positivity)
  refine ⟨act ((m : ℂ) * (2 * Real.pi * I)) (a, b), ⟨_, rfl⟩, ?_⟩
  set θ : ℝ := 2 * Real.pi * ((m : ℝ) * Real.sqrt 2 + n - 1 / 2) with hθ
  have h1 : exp ((m : ℂ) * (2 * Real.pi * I)) = 1 := Complex.exp_int_mul_two_pi_mul_I m
  have h2 : exp ((Real.sqrt 2 : ℂ) * ((m : ℂ) * (2 * Real.pi * I))) = - exp (I * θ) := by
    have : (Real.sqrt 2 : ℂ) * ((m : ℂ) * (2 * Real.pi * I)) = I * θ + Real.pi * I + ((-n : ℤ) : ℂ) * (2 * Real.pi * I) := by
      rw [hθ]; push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I (-n)]
    ring
  have hθb : |θ| * ‖b‖ < ε := by
    have h3 : |θ| = 2 * Real.pi * |(m : ℝ) * Real.sqrt 2 + n - 1 / 2| := by
      rw [hθ, abs_mul, abs_of_pos (by positivity)]
    rw [h3]
    have hpi : 0 < 2 * Real.pi := by positivity
    calc 2 * Real.pi * |(m : ℝ) * Real.sqrt 2 + n - 1 / 2| * ‖b‖
        ≤ 2 * Real.pi * (ε / (2 * Real.pi * ‖b‖ + 1)) * ‖b‖ := by gcongr
      _ < ε := by
        rw [mul_assoc, mul_comm _ ‖b‖, ← mul_assoc, mul_div_assoc']
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
  rw [Prod.dist_eq]
  simp only [act, h1, h2, one_mul]
  apply max_lt
  · simpa using hε
  · rw [dist_eq_norm]
    have : -b - -exp (I * θ) * b = - (b * (1 - exp (I * θ))) := by ring
    rw [this, norm_neg, norm_mul, mul_comm]
    calc ‖1 - exp (I * θ)‖ * ‖b‖ ≤ ‖(θ : ℝ)‖ * ‖b‖ := by
          gcongr
          rw [norm_sub_rev]
          exact Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = |θ| * ‖b‖ := by rw [Real.norm_eq_abs]
      _ < ε := hθb

lemma not_mem_flip (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) : (a, -b) ∉ orbit act (a, b) := by
  rintro ⟨t, ht⟩
  simp only [act, Prod.mk.injEq] at ht
  obtain ⟨h1, h2⟩ := ht
  have he1 : exp t = 1 := by
    have := mul_right_cancel₀ ha (h1.trans (one_mul a).symm)
    exact this
  have he2 : exp ((Real.sqrt 2 : ℂ) * t) = -1 := by
    have : exp ((Real.sqrt 2 : ℂ) * t) * b = (-1) * b := by rw [h2]; ring
    exact mul_right_cancel₀ hb this
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he1
  have he3 : exp (2 * ((Real.sqrt 2 : ℂ) * t)) = 1 := by
    rw [two_mul, Complex.exp_add, he2]; norm_num
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp he3
  rw [hn] at hk
  have hI : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hk2 : (2 * Real.sqrt 2 * n : ℂ) = k := by
    have := hk
    have e : 2 * ((Real.sqrt 2 : ℂ) * (n * (2 * Real.pi * I))) = (2 * Real.sqrt 2 * n) * (2 * Real.pi * I) := by ring
    rw [e] at this
    exact mul_right_cancel₀ hI this
  have hk3 : (2 * Real.sqrt 2 * n : ℝ) = k := by exact_mod_cast hk2
  by_cases hn0 : n = 0
  · subst hn0
    simp at hn
    rw [hn] at he2
    simp at he2
    norm_num at he2
  · apply irrational_sqrt_two
    refine ⟨(k : ℚ) / (2 * n), ?_⟩
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    push_cast
    field_simp
    linarith

end M4_295032

open M4_295032 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295032.main) := by
  intro h
  obtain ⟨y, hyU, -, hcl⟩ := h _ isOpenU act isHol (1, 1) ⟨one_ne_zero, one_ne_zero⟩
  obtain ⟨a, b⟩ := y
  have hy : a ≠ 0 ∧ b ≠ 0 := hyU
  exact not_mem_flip a b hy.1 hy.2 (hcl ⟨mem_closure_flip a b hy.2, hy.1, neg_ne_zero.mpr hy.2⟩)
