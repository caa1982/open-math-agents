import OMAStatements.S_oeis_a201227
import Mathlib

open OMA.S_oeis_a201227

namespace HV201227

theorem closed (s : ℝ) (hs : s ^ 2 = 5) : ∀ n : ℕ, 1 ≤ n →
    (a n : ℝ) = (6750 + 3375 * s) * (9 + 4 * s) ^ n + (6750 - 3375 * s) * (9 - 4 * s) ^ n
      - 37125 := by
  have hL : (9 + 4 * s) ^ 2 = 18 * (9 + 4 * s) - 1 := by linear_combination 16 * hs
  have hM : (9 - 4 * s) ^ 2 = 18 * (9 - 4 * s) - 1 := by linear_combination 16 * hs
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    match n, hn, ih with
    | 1, _, _ =>
      have : (a 1 : ℝ) = 219375 := by norm_num [a]
      rw [this]; linear_combination (-27000) * hs
    | 2, _, _ =>
      have : (a 2 : ℝ) = 4566375 := by norm_num [a]
      rw [this]; linear_combination (-702000) * hs
    | 3, _, _ =>
      have : (a 3 : ℝ) = 82569375 := by norm_num [a]
      rw [this]; linear_combination (-(432000 * s ^ 2 + 14553000)) * hs
    | m + 4, _, ih =>
      have e : (a (m + 4) : ℝ) = 19 * a (m + 3) - 19 * a (m + 2) + a (m + 1) := by
        simp only [a]; push_cast; ring
      rw [e, ih (m + 3) (by omega) (by omega), ih (m + 2) (by omega) (by omega),
        ih (m + 1) (by omega) (by omega)]
      linear_combination
        (-((6750 + 3375 * s) * (9 + 4 * s) ^ (m + 1) * ((9 + 4 * s) - 1))) * hL +
        (-((6750 - 3375 * s) * (9 - 4 * s) ^ (m + 1) * ((9 - 4 * s) - 1))) * hM

end HV201227

open HV201227 in
theorem OMA.solution : type_of% @OMA.S_oeis_a201227.main := by
  set s := Real.sqrt 5 with hsdef
  have hs : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have s2 : 2 < s := by
    rw [hsdef, show (2:ℝ) = Real.sqrt 4 by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have s3 : s < 3 := by nlinarith
  set L := 9 + 4 * s with hL
  set M := 9 - 4 * s with hM
  set A := 6750 + 3375 * s with hA
  set B := 6750 - 3375 * s with hB
  have Lpos : 0 < L := by rw [hL]; linarith
  have Mpos : 0 < M := by rw [hM]; nlinarith
  have hLM : M < L := by rw [hL, hM]; linarith
  have Apos : 0 < A := by rw [hA]; linarith
  have hu : Filter.Tendsto (fun n : ℕ => (M / L) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos Mpos Lpos).le ((div_lt_one Lpos).mpr hLM)
  have hv : Filter.Tendsto (fun n : ℕ => (1 / L) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one Lpos).mpr (by rw [hL]; linarith))
  have hlim : Filter.Tendsto
      (fun n : ℕ => (A * L + B * M * (M / L) ^ n + (-37125) * (1 / L) ^ n) /
        (A + B * (M / L) ^ n + (-37125) * (1 / L) ^ n)) Filter.atTop (nhds L) := by
    have h1 := ((tendsto_const_nhds (x := A * L)).add
      ((tendsto_const_nhds (x := B * M)).mul hu)).add
      ((tendsto_const_nhds (x := (-37125 : ℝ))).mul hv)
    have h2 := ((tendsto_const_nhds (x := A)).add
      ((tendsto_const_nhds (x := B)).mul hu)).add
      ((tendsto_const_nhds (x := (-37125 : ℝ))).mul hv)
    have h3 := h1.div h2 (by simp; exact Apos.ne')
    simp only [mul_zero, add_zero] at h3
    rwa [mul_div_cancel_left₀ L Apos.ne'] at h3
  refine hlim.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun n hn => ?_⟩
  rw [closed s hs (n + 1) (by omega), closed s hs n hn]
  have hLn : L ^ n ≠ 0 := pow_ne_zero _ Lpos.ne'
  rw [← mul_div_mul_left _ _ hLn]
  congr 1
  · rw [div_pow, div_pow, one_pow, pow_succ, pow_succ]
    field_simp
    ring
  · rw [div_pow, div_pow, one_pow]
    field_simp
    ring
