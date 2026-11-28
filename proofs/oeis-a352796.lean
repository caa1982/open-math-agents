import OMAStatements.S_oeis_a352796
import Mathlib

open OMA.S_oeis_a352796

lemma a352796_fwd (m : ℕ) (hm : 1 ≤ m) (h : HasConsecDivSum m) : IsBipronic m := by
  obtain ⟨d1, d2, ⟨b, hb⟩, ⟨e, he⟩, h⟩ := h
  have hd1 : 0 < d1 := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
  have hd2 : 0 < d2 := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
  have hb' : m / d1 = b := by rw [hb, Nat.mul_div_cancel_left b hd1]
  have he' : m / d2 = e := by rw [he, Nat.mul_div_cancel_left e hd2]
  rw [hb', he'] at h
  have hAB : (d1 : ℤ) * b = m := by exact_mod_cast hb.symm
  have hCE : (d2 : ℤ) * e = m := by exact_mod_cast he.symm
  have hs : (d1 : ℤ) + b + 1 = d2 + e := by exact_mod_cast h
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hU0 : 0 ≤ |(d1 : ℤ) - b| := abs_nonneg _
  have hU : |(d1 : ℤ) - b| ^ 2 = ((d1 : ℤ) - b) ^ 2 := sq_abs _
  have hV : |(d2 : ℤ) - e| ^ 2 = ((d2 : ℤ) - e) ^ 2 := sq_abs _
  have hV0 : 0 ≤ |(d2 : ℤ) - e| := abs_nonneg _
  generalize |(d1 : ℤ) - b| = U at hU0 hU
  generalize |(d2 : ℤ) - e| = V at hV0 hV
  have hpq : (V - U) * (V + U) = 2 * ((d1 : ℤ) + b) + 1 := by
    linear_combination hV - hU - ((d2 : ℤ) + e + d1 + b + 1) * hs - 4 * hCE + 4 * hAB
  have hodd : Odd ((V - U) * (V + U)) := ⟨(d1 : ℤ) + b, hpq⟩
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := Int.odd_mul.mp hodd
  have hpos : 0 < V - U := by
    by_contra hc
    have : (V - U) * (V + U) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) (by linarith)
    have : (0 : ℤ) ≤ (d1 : ℤ) + b := by positivity
    linarith
  have hVx : V = x + y + 1 := by linarith
  have hUx : U = y - x := by linarith
  rw [hVx] at hV
  rw [hUx] at hU
  have hsum2 : 2 * ((d1 : ℤ) + b) = 2 * (2 * x * y + x + y) := by
    linear_combination hU - hV + ((d2 : ℤ) + e + d1 + b + 1) * hs + 4 * hCE - 4 * hAB
  have hsum : (d1 : ℤ) + b = 2 * x * y + x + y := by linarith
  have hM4 : 4 * (m : ℤ) = 4 * (x * (x + 1) * y * (y + 1)) := by
    linear_combination -4 * hAB + ((d1 : ℤ) + b + 2 * x * y + x + y) * hsum + hU
  have hM : (m : ℤ) = x * (x + 1) * y * (y + 1) := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hyx : x ≤ y := by linarith
  have hx1 : 1 ≤ x := by
    by_contra hc
    have : x = 0 := by omega
    rw [this] at hM
    simp at hM
    omega
  refine ⟨x.toNat, y.toNat, by omega, by omega, ?_⟩
  have hx' : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg (by omega)
  have hy' : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg (by omega)
  zify
  rw [hx', hy']
  exact hM

lemma a352796_bwd (m : ℕ) (h : IsBipronic m) : HasConsecDivSum m := by
  obtain ⟨x, y, hx, hy, rfl⟩ := h
  have h1 : x * (x + 1) * y * (y + 1) / (y * (x + 1)) = x * (y + 1) := by
    rw [show x * (x + 1) * y * (y + 1) = y * (x + 1) * (x * (y + 1)) by ring]
    exact Nat.mul_div_cancel_left _ (by positivity)
  have h2 : x * (x + 1) * y * (y + 1) / ((x + 1) * (y + 1)) = x * y := by
    rw [show x * (x + 1) * y * (y + 1) = (x + 1) * (y + 1) * (x * y) by ring]
    exact Nat.mul_div_cancel_left _ (by positivity)
  refine ⟨y * (x + 1), (x + 1) * (y + 1), ⟨x * (y + 1), by ring⟩, ⟨x * y, by ring⟩, ?_⟩
  rw [h1, h2]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a352796.main := by
  intro m hm
  have key : HasConsecDivSum m ↔ IsBipronic m := ⟨a352796_fwd m hm, a352796_bwd m⟩
  show (1 ≤ m ∧ ¬ HasConsecDivSum m) ↔ _
  rw [key]
  tauto
