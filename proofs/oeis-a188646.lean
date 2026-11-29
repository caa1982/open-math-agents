import OMAStatements.S_oeis_a188646
import Mathlib

open OMA.S_oeis_a188646

namespace P188646

theorem kinv (x : ℕ) (hx : 1 ≤ x) (y : ℤ) (hy : y = 1 ∨ y = -1) :
    0 < k x y ∧ k x y * (Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ)) - x) ^ 2 = 1 ∧
      k x y + (Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ)) - x) ^ 2 = 4 * (x : ℝ) ^ 2 + 2 * y := by
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy' : (y : ℝ) = 1 ∨ (y : ℝ) = -1 := by
    rcases hy with h | h <;> [left; right] <;> simp [h]
  have hnn : 0 ≤ (x : ℝ) ^ 2 + (y : ℝ) := by rcases hy' with h | h <;> rw [h] <;> nlinarith
  have hs := Real.sq_sqrt hnn
  have hs0 := Real.sqrt_nonneg ((x : ℝ) ^ 2 + (y : ℝ))
  set r := Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ))
  unfold k
  refine ⟨by positivity, ?_, ?_⟩
  · have : (r + x) * (r - x) = y := by nlinarith
    have h2 : ((r + x) * (r - x)) ^ 2 = 1 := by rw [this]; rcases hy' with h | h <;> rw [h] <;> norm_num
    rw [← h2]; ring
  · nlinarith

end P188646

open P188646 in
theorem OMA.solution : type_of% @OMA.S_oeis_a188646.main := by
  intro x hx y hy
  obtain ⟨hK, hKw, hsum⟩ := kinv x hx y hy
  set K := k x y with hKdef
  set w := (Real.sqrt ((x : ℝ) ^ 2 + (y : ℝ)) - x) ^ 2
  have hK' : K ≠ 0 := hK.ne'
  have hstep : ∀ n, a x y (n + 1) = a x y n * K - (K - 1) * w ^ (n + 1) := by
    intro n
    have hpow : K ^ (n + 1) * w ^ (n + 1) = 1 := by rw [← mul_pow, hKw, one_pow]
    show a x y n * K - (K - 1) / K ^ (n + 1) = _
    congr 1
    rw [div_eq_iff (pow_ne_zero _ hK')]
    linear_combination (-(K - 1)) * hpow
  have hrec : ∀ n, a x y (n + 2) = (4 * (x : ℝ) ^ 2 + 2 * y) * a x y (n + 1) - a x y n := by
    intro n
    rw [← hsum]
    have h2 := hstep (n + 1)
    have h1 := hstep n
    linear_combination h2 - w * h1 - a x y n * hKw
  have key : ∀ n, (∃ m : ℤ, a x y n = m) ∧ (∃ m : ℤ, a x y (n + 1) = m) := by
    intro n
    induction n with
    | zero =>
      refine ⟨⟨1, by rw [show a x y 0 = 1 from rfl]; norm_num⟩, ⟨4 * x ^ 2 + 2 * y - 1, ?_⟩⟩
      rw [hstep, show a x y 0 = 1 from rfl]
      push_cast
      linear_combination hsum - hKw
    | succ n ih =>
      obtain ⟨⟨m0, h0⟩, ⟨m1, h1⟩⟩ := ih
      refine ⟨⟨m1, h1⟩, ⟨(4 * x ^ 2 + 2 * y) * m1 - m0, ?_⟩⟩
      rw [hrec, h0, h1]
      push_cast
      ring
  exact fun n => (key n).1
