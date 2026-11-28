import OMAStatements.S_oeis_a120062
import Mathlib

open OMA.S_oeis_a120062

theorem keyineq (r X Y Z : ℤ) (hr : 1 ≤ r) (hZ : 1 ≤ Z) (hYZ : Z ≤ Y) (hXY : Y ≤ X)
    (h : X * Y * Z = r ^ 2 * (X + Y + Z)) : X + Y ≤ r ^ 4 + 3 * r ^ 2 + 1 := by
  have hX : 1 ≤ X := by linarith
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  set P := Y * Z - r ^ 2 with hP
  have hXP : X * P = r ^ 2 * (Y + Z) := by rw [hP]; linear_combination h
  have hP1 : 1 ≤ P := by
    by_contra hc
    push Not at hc
    have : X * P ≤ 0 := by nlinarith
    have : 0 < r ^ 2 * (Y + Z) := mul_pos (by nlinarith) (by linarith)
    linarith
  have hP2 : P ≤ 2 * r ^ 2 := by
    by_contra hc
    push Not at hc
    have : X * P > X * (2 * r ^ 2) := by nlinarith
    have : r ^ 2 * (Y + Z) ≤ 2 * r ^ 2 * X := by nlinarith
    linarith
  have hr4 : r ^ 2 ≤ r ^ 4 := by nlinarith
  have hPr : P ≤ r ^ 4 + r ^ 2 := by linarith
  have h1 : 0 ≤ (Y - 1) * (Z - 1) := by nlinarith
  have h2 : 0 ≤ (P - 1) * (r ^ 4 + r ^ 2 - P) := by nlinarith
  have h3 : Y ≤ r ^ 2 + P := by rw [hP]; nlinarith
  have hmain : P * (X + Y) ≤ P * (r ^ 4 + 3 * r ^ 2 + 1) := by
    have e : P * (X + Y) = r ^ 2 * (Y + Z) + P * Y := by linear_combination hXP
    rw [e]
    have hYZ1 : Y + Z ≤ Y * Z + 1 := by nlinarith
    have : r ^ 2 * (Y + Z) ≤ r ^ 2 * (r ^ 2 + P + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have : P * Y ≤ P * (r ^ 2 + P) := mul_le_mul_of_nonneg_left h3 (by linarith)
    nlinarith
  exact le_of_mul_le_mul_left hmain (by linarith)

theorem OMA.solution : type_of% @OMA.S_oeis_a120062.main := by
  intro n hn
  refine ⟨⟨n ^ 2 + 2, n ^ 4 + 2 * n ^ 2 + 1, ?_⟩, ?_⟩
  · have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ (by omega)
    refine ⟨by omega, by nlinarith, by nlinarith, by nlinarith, ?_⟩
    push_cast
    ring
  · rintro a b c ⟨ha, hab, hbc, hca, heq⟩
    set x : ℤ := (b : ℤ) + c - a with hx
    set y : ℤ := (a : ℤ) + c - b with hy
    set z : ℤ := (a : ℤ) + b - c with hz
    have hsum : (a : ℤ) + b + c = x + y + z := by rw [hx, hy, hz]; ring
    have hev : Even (x * y * z) := by
      rw [heq]; exact ⟨2 * (n : ℤ) ^ 2 * ((a : ℤ) + b + c), by ring⟩
    have hxy : Even (x - y) := ⟨(b : ℤ) - a, by rw [hx, hy]; ring⟩
    have hyz : Even (y - z) := ⟨(c : ℤ) - b, by rw [hy, hz]; ring⟩
    have hxe : Even x ∧ Even y ∧ Even z := by
      rcases Int.even_mul.mp hev with h | h
      · rcases Int.even_mul.mp h with h' | h'
        · exact ⟨h', (Int.even_sub.mp hxy).mp h', (Int.even_sub.mp hyz).mp ((Int.even_sub.mp hxy).mp h')⟩
        · exact ⟨(Int.even_sub.mp hxy).mpr h', h', (Int.even_sub.mp hyz).mp h'⟩
      · have hy' := (Int.even_sub.mp hyz).mpr h
        exact ⟨(Int.even_sub.mp hxy).mpr hy', hy', h⟩
    obtain ⟨⟨X, hX⟩, ⟨Y, hY⟩, ⟨Z, hZ⟩⟩ := hxe
    have hc : (c : ℤ) = X + Y := by
      have : x + y = 2 * c := by rw [hx, hy]; ring
      linarith
    have hXYZ : X * Y * Z = (n : ℤ) ^ 2 * (X + Y + Z) := by
      have : x * y * z = 4 * (n : ℤ) ^ 2 * (x + y + z) := by rw [← hsum]; exact heq
      rw [hX, hY, hZ] at this
      have h8 : (8 : ℤ) * (X * Y * Z) = 8 * ((n : ℤ) ^ 2 * (X + Y + Z)) := by linear_combination this
      exact mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) h8
    have hZ1 : 1 ≤ Z := by
      have : 0 < z := by rw [hz]; omega
      linarith
    have hZY : Z ≤ Y := by
      have : z ≤ y := by rw [hz, hy]; omega
      linarith
    have hYX : Y ≤ X := by
      have : y ≤ x := by rw [hy, hx]; omega
      linarith
    have := keyineq n X Y Z (by exact_mod_cast hn) hZ1 hZY hYX hXYZ
    have hc' : (c : ℤ) ≤ (n : ℤ) ^ 4 + 3 * (n : ℤ) ^ 2 + 1 := by rw [hc]; exact this
    exact_mod_cast hc'
