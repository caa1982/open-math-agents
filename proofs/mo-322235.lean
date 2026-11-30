import OMAStatements.S_mo_322235
import Mathlib

open OMA.S_mo_322235

/- Proof by induction on k. With C(x, k+1) = C(x, k) (x - k) / (k + 1), the product rule gives
(k+1) C'(x, k+1) = (x - k) C'(x, k) + C(x, k). On the right side, (k+1-i) C(x-i, k+1-i) =
(x - k) C(x-i, k-i) turns the claimed sum for k+1 into (x - k) times the sum for k plus
1 + sum_{i=1..k} C(x-i, k+1-i), and the last sum telescopes (Pascal) to C(x, k) - 1. -/

lemma hv_rec (x : ℝ) (k : ℕ) : Ring.choose x (k + 1) = Ring.choose x k * (x - k) / (k + 1) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right, Polynomial.smeval_mul,
    Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
  simp only [smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, pow_one, pow_zero, nsmul_eq_mul,
    mul_one, Nat.cast_add, Nat.cast_one]
  have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h2 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

lemma hv_tele (k : ℕ) : ∀ x : ℝ,
    ∑ j ∈ Finset.range k, Ring.choose (x - ((j + 1 : ℕ) : ℝ)) (k - j) = Ring.choose x k - 1 := by
  induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    rw [Finset.sum_range_succ']
    have h := ih (x - 1)
    have e1 : ∀ j ∈ Finset.range k, Ring.choose (x - ((j + 1 + 1 : ℕ) : ℝ)) (k + 1 - (j + 1)) =
        Ring.choose (x - 1 - ((j + 1 : ℕ) : ℝ)) (k - j) := by
      intro j _
      congr 1
      · push_cast; ring
      · omega
    rw [Finset.sum_congr rfl e1, h]
    have hp := Ring.choose_succ_succ (x - 1) k
    rw [sub_add_cancel] at hp
    rw [hp]
    simp
    ring

lemma hv_main (k : ℕ) : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Ring.choose y k)
    (∑ j ∈ Finset.range k, (1 / ((j + 1 : ℕ) : ℝ)) *
      Ring.choose (x - ((j + 1 : ℕ) : ℝ)) (k - (j + 1))) x := by
  induction k with
  | zero =>
    intro x
    simp only [Ring.choose_zero_right, Finset.range_zero, Finset.sum_empty]
    exact hasDerivAt_const x (1 : ℝ)
  | succ k ih =>
    intro x
    have hf : (fun y : ℝ => Ring.choose y (k + 1)) =
        fun y : ℝ => Ring.choose y k * (y - (k : ℝ)) / ((k : ℝ) + 1) := funext fun y => hv_rec y k
    rw [hf]
    have hd := ((ih x).mul ((hasDerivAt_id x).sub_const (k : ℝ))).div_const ((k : ℝ) + 1)
    have hfun : (fun x => ((fun y : ℝ => Ring.choose y k) * fun x => id x - (k : ℝ)) x /
        ((k : ℝ) + 1)) = fun y : ℝ => Ring.choose y k * (y - (k : ℝ)) / ((k : ℝ) + 1) := by
      funext y; simp
    rw [hfun] at hd
    refine hd.congr_deriv ?_
    symm
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp only [id]
    rw [eq_div_iff hk]
    rw [Finset.sum_range_succ, add_mul, Finset.sum_mul]
    have hterm : ∀ j ∈ Finset.range k,
        (1 / ((j + 1 : ℕ) : ℝ)) * Ring.choose (x - ((j + 1 : ℕ) : ℝ)) (k + 1 - (j + 1)) * ((k : ℝ) + 1) =
        (1 / ((j + 1 : ℕ) : ℝ)) * Ring.choose (x - ((j + 1 : ℕ) : ℝ)) (k - (j + 1)) * (x - k) +
          Ring.choose (x - ((j + 1 : ℕ) : ℝ)) (k - j) := by
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have e : k + 1 - (j + 1) = (k - (j + 1)) + 1 := by omega
      have e2 : k - j = (k - (j + 1)) + 1 := by omega
      rw [e, e2, hv_rec]
      have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hc : (((k - (j + 1) : ℕ) : ℝ)) = (k : ℝ) - j - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc]
      have hden : (k : ℝ) - j - 1 + 1 ≠ 0 := by
        have : (j : ℝ) < k := by exact_mod_cast hjk
        linarith
      field_simp
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hv_tele k x, Nat.sub_self,
      Ring.choose_zero_right]
    have h1 : 1 / ((k + 1 : ℕ) : ℝ) * 1 * ((k : ℝ) + 1) = 1 := by push_cast; field_simp
    rw [h1, ← Finset.sum_mul]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_322235.main := by
  intro k x
  have hI : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := by ext; simp
  rw [(hv_main k x).deriv, hI, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm 1 j]
