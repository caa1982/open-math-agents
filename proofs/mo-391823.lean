import OMAStatements.S_mo_391823
import Mathlib

open OMA.S_mo_391823
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_391823.main := by
  intro m d Z f V l
  have hdet : (rows Z).det ≠ 0 := by
    intro h
    obtain ⟨c, hc0, hc⟩ := (Matrix.exists_vecMul_eq_zero_iff).2 h
    apply hc0
    have hs : ∑ i, c i • Z i = 0 := by
      funext j
      have := congrFun hc j
      simpa [Matrix.vecMul, dotProduct, rows, Finset.sum_apply] using this
    funext i
    exact Fintype.linearIndependent_iff.1 Z.linearIndependent c hs i
  have key : ∀ v : Profile (m+d),
      ((rows Z).updateRow l v).det = Z.repr v l * (rows Z).det := by
    intro v
    have h := Matrix.det_updateRow_sum (rows Z) l (fun k => Z.repr v k)
    rw [show (∑ k, Z.repr v k • rows Z k) = v from Z.sum_repr v] at h
    simpa [smul_eq_mul] using h
  have p2 : ∀ w : Profile d, evaluation (skew Z f V l) w =
      ((rows Z).updateRow l (replacement f V w)).det / (rows Z).det := by
    intro w
    rw [key, mul_div_assoc, div_self hdet, mul_one]
    simp only [evaluation, skew, replacement, map_sum, map_smul, Finsupp.coe_finset_sum,
      Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  refine ⟨hdet, p2, fun t => ?_, fun N => p2 _⟩
  rw [← p2]
  simp [evaluation, unitWeight]
