import OMAStatements.S_mo_357708
import Mathlib

open OMA.S_mo_357708

lemma hv15_jordan : IsJordanProduct (fun x y : ℝ => x * y) :=
  ⟨fun x y => mul_comm x y, fun x y z => add_mul x y z, fun c x y => by simp [smul_eq_mul]; ring,
    fun x y => by ring⟩

lemma hv15_simple : IsSimpleJordan (fun x y : ℝ => x * y) := fun S _ => Ideal.eq_bot_or_top S

lemma hv15_inner (c : ℝ) (hc : 0 < c) :
    IsEuclideanJordanInner (fun x y : ℝ => x * y) (fun x y => c * (x * y)) := by
  refine ⟨fun x y => by ring, fun x y z => by ring, fun d x y => by simp [smul_eq_mul]; ring,
    fun x => mul_nonneg hc.le (mul_self_nonneg x), fun x hx => ?_, fun x y z => by ring⟩
  have : x * x = 0 := by
    rcases mul_eq_zero.mp hx with h | h
    · linarith
    · exact h
  exact mul_self_eq_zero.mp this

lemma hv15_prod (c : ℝ) (hc : 0 < c) :
    IsEuclideanJordanInner (productMul (fun x y : ℝ => x * y) (fun x y : ℝ => x * y))
      (fun p q => p.1 * q.1 + c * (p.2 * q.2)) := by
  refine ⟨fun p q => by ring, fun p q r => by simp; ring, fun d p q => by simp [smul_eq_mul]; ring,
    fun p => add_nonneg (mul_self_nonneg _) (mul_nonneg hc.le (mul_self_nonneg _)), fun p hp => ?_, fun p q r => by simp [productMul]; ring⟩
  have h1 : p.1 * p.1 = 0 := by nlinarith [mul_self_nonneg p.1, mul_self_nonneg p.2]
  have h2 : p.2 * p.2 = 0 := by
    have : c * (p.2 * p.2) = 0 := by nlinarith [mul_self_nonneg p.1, mul_self_nonneg p.2]
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  exact Prod.ext (mul_self_eq_zero.mp h1) (mul_self_eq_zero.mp h2)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357708.main) := by
  intro h
  have := h ℝ ℝ (fun x y => x * y) (fun x y => x * y) hv15_jordan hv15_jordan hv15_simple hv15_simple
    ⟨_, hv15_inner 1 one_pos⟩ ⟨_, hv15_inner 1 one_pos⟩ _ _ (hv15_prod 1 one_pos) (hv15_prod 2 two_pos)
  have h2 := congrFun (congrFun this (0, 1)) (0, 1)
  norm_num at h2
