import OMAStatements.S_oeis_a224300
import Mathlib

open OMA.S_oeis_a224300

/- TRUE by direct evaluation of the map on each of the ten rationals: the numerator parity
decides between halving and x to 3x + 1. -/

lemma hv_num (a : ℤ) (h : Nat.Coprime a.natAbs 7) : ((a : ℚ) / 7).num = a := by
  have := Rat.num_div_eq_of_coprime (a := a) (b := 7) (by norm_num) (by simpa using h)
  simpa using this

lemma hv_step (a : ℤ) (h : Nat.Coprime a.natAbs 7) :
    collatzRat ((a : ℚ) / 7) = if (2 : ℤ) ∣ a then (a : ℚ) / 7 / 2 else 3 * ((a : ℚ) / 7) + 1 := by
  unfold collatzRat
  rw [hv_num a h]

theorem OMA.solution : type_of% @OMA.S_oeis_a224300.main := by
  have e1 := hv_step (-1) (by norm_num)
  have e2 := hv_step 4 (by norm_num)
  have e3 := hv_step 2 (by norm_num)
  have e4 := hv_step 1 (by norm_num)
  have e5 := hv_step 10 (by norm_num)
  have e6 := hv_step 5 (by norm_num)
  have e7 := hv_step 22 (by norm_num)
  have e8 := hv_step 11 (by norm_num)
  have e9 := hv_step 40 (by norm_num)
  have e10 := hv_step 20 (by norm_num)
  push_cast at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; norm_num
  · rw [e2]; norm_num
  · rw [e3]; norm_num
  · rw [e4]; norm_num
  · rw [e5]; norm_num
  · rw [e6]; norm_num
  · rw [e7]; norm_num
  · rw [e8]; norm_num
  · rw [e9]; norm_num
  · rw [e10]; norm_num
