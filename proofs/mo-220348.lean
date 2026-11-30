import OMAStatements.S_mo_220348
import Mathlib

open OMA.S_mo_220348
open scoped BigOperators

/-- Witness: the point (0,1) lies strictly inside the triangle with vertices (0,2), (-1,0),
(1,0), a configuration that is not in convex position (an open condition, not a degenerate one).
For any meeting point x the distance to (0,1) is strictly less than the weighted average
(1/2)|x-(0,2)| + (1/4)|x-(-1,0)| + (1/4)|x-(1,0)|, so the six totals can never all agree. -/
theorem hv_sameRay (a b : Plane) (h : SameRay ℝ a b) :
    a 0 * b 1 = a 1 * b 0 ∧ 0 ≤ a 0 * b 0 + a 1 * b 1 := by
  rcases h with h | h | ⟨r1, r2, h1, h2, h⟩
  · subst h; simp
  · subst h; simp
  · have e0 := congrArg (fun v : Plane => v 0) h
    have e1 := congrArg (fun v : Plane => v 1) h
    simp only [PiLp.smul_apply, smul_eq_mul] at e0 e1
    have ha0 : a 0 = r2 / r1 * b 0 := by field_simp; linarith
    have ha1 : a 1 = r2 / r1 * b 1 := by field_simp; linarith
    rw [ha0, ha1]
    have : 0 ≤ r2 / r1 := by positivity
    constructor
    · ring
    · nlinarith [sq_nonneg (b 0), sq_nonneg (b 1)]

theorem hv_key (x : Plane) :
    dist x !₂[0, 1] < (1/2) * dist x !₂[0, 2] + (1/4) * dist x !₂[-1, 0] +
      (1/4) * dist x !₂[1, 0] := by
  simp only [dist_eq_norm]
  have hA : x - !₂[0, 1] = (1/2 : ℝ) • ((x - !₂[0, 2]) + x) := by
    ext i; fin_cases i <;> simp <;> ring
  have hB : x = (1/2 : ℝ) • ((x - !₂[-1, 0]) + (x - !₂[1, 0])) := by
    ext i; fin_cases i <;> simp <;> ring
  have nA : ‖x - !₂[0, 1]‖ = (1/2) * ‖(x - !₂[0, 2]) + x‖ := by
    rw [hA, norm_smul]; norm_num
  have nB : ‖x‖ = (1/2) * ‖(x - !₂[-1, 0]) + (x - !₂[1, 0])‖ := by
    conv_lhs => rw [hB]
    rw [norm_smul]; norm_num
  have tA := norm_add_le (x - !₂[0, 2]) x
  have tB := norm_add_le (x - !₂[-1, 0]) (x - !₂[1, 0])
  by_cases sA : SameRay ℝ (x - !₂[0, 2]) x
  · by_cases sB : SameRay ℝ (x - !₂[-1, 0]) (x - !₂[1, 0])
    · exfalso
      obtain ⟨c1, -⟩ := hv_sameRay _ _ sA
      obtain ⟨c2, c3⟩ := hv_sameRay _ _ sB
      simp at c1 c2 c3
      have hx1 : x 1 = 0 := by nlinarith
      have hx0 : x 0 = 0 := by nlinarith
      rw [hx0, hx1] at c3
      norm_num at c3
    · have := norm_add_lt_of_not_sameRay sB
      nlinarith
  · have := norm_add_lt_of_not_sameRay sA
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_220348.main := by
  refine ⟨![!₂[0, 1], !₂[0, 2], !₂[-1, 0], !₂[1, 0], !₂[5, 5], !₂[7, 3]], ?_, ?_⟩
  · intro i j h
    have h0 := congrArg (fun v : Plane => v 0) h
    have h1 := congrArg (fun v : Plane => v 1) h
    fin_cases i <;> fin_cases j <;> simp at h0 h1 ⊢ <;> (try linarith)
  · intro n hn p hall
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun k _ => hv_key (p k))
    have e1 : ∑ k, dist (p k) !₂[0, 1] = ∑ k, dist (p k) !₂[0, 2] := hall 0 1
    have e2 : ∑ k, dist (p k) !₂[0, 1] = ∑ k, dist (p k) !₂[-1, 0] := hall 0 2
    have e3 : ∑ k, dist (p k) !₂[0, 1] = ∑ k, dist (p k) !₂[1, 0] := hall 0 3
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum] at hlt
    linarith
