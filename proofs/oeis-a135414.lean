import OMAStatements.S_oeis_a135414
import Mathlib

open OMA.S_oeis_a135414

namespace HB135414

lemma phi_sq : phi ^ 2 = 1 - phi := by
  unfold phi
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  linear_combination h / 4

lemma sqrt5_lo : (2.236 : ℝ) < √5 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

lemma sqrt5_hi : √5 < (2.2362 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma phi_lo : (0.618 : ℝ) < phi := by
  unfold phi; linarith [sqrt5_lo]

lemma phi_hi : phi < (0.6181 : ℝ) := by
  unfold phi; linarith [sqrt5_hi]

lemma phi_irr : Irrational phi := by
  have := ((Nat.prime_five.irrational_sqrt).sub_intCast 1).div_natCast (m := 2) (by norm_num)
  unfold phi
  convert this using 1
  push_cast
  ring

lemma irr (k j : ℤ) (h : (k : ℝ) * phi = j) : k = 0 := by
  by_contra hk
  exact (phi_irr.intCast_mul hk).ne_int j h

lemma core (φ u : ℝ) (h2 : φ ^ 2 = 1 - φ) (hl : 0.618 < φ) (hh : φ < 0.6181) (hu0 : 0 < u)
    (hu1 : u < 1) (n1 : u ≠ 2 - 3 * φ) (n2 : u ≠ 2 * φ - 1) (n3 : u ≠ 1 - φ) (n4 : u ≠ φ) (c : ℤ)
    (hc : c = 2 + ⌊u - 2 * φ⌋ + ⌊u - φ⌋ - ⌊u + φ⌋) :
    4 + ⌊u + φ⌋ - ⌊u + 3 * φ⌋ + ⌊(c : ℝ) * φ - u - u * φ⌋ + ⌊((c : ℝ) + 1) * φ - u - u * φ⌋ -
      ⌊((c : ℝ) + 3) * φ - u - u * φ⌋ = 0 := by
  have hφ0 : 0 < φ := by linarith
  rcases lt_or_gt_of_ne n1 with hhi1 | hlo2
  · have hlo1 := hu0
    have pl' : 0 < u * φ := by nlinarith [mul_lt_mul_of_pos_right hlo1 hφ0]
    have ph' : u * φ < 5 * φ - 3 := by nlinarith [mul_lt_mul_of_pos_right hhi1 hφ0]
    have eA1 : ⌊u + φ⌋ = (0 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eA3 : ⌊u + 3 * φ⌋ = (1 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eB2 : ⌊u - 2 * φ⌋ = (-2 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eB1 : ⌊u - φ⌋ = (-1 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hc' : c = (-1 : ℤ) := by rw [hc, eB2, eB1, eA1]; norm_num
    subst hc'
    have eD0 : ⌊(((-1 : ℤ) : ℝ)) * φ - u - u * φ⌋ = (-1 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eD1 : ⌊(((-1 : ℤ) : ℝ) + 1) * φ - u - u * φ⌋ = (-1 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eD3 : ⌊(((-1 : ℤ) : ℝ) + 3) * φ - u - u * φ⌋ = (1 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [eA1, eA3, eD0, eD1, eD3]; norm_num
  rcases lt_or_gt_of_ne n2 with hhi2 | hlo3
  · have pl' : 5 * φ - 3 < u * φ := by nlinarith [mul_lt_mul_of_pos_right hlo2 hφ0]
    have ph' : u * φ < 2 - 3 * φ := by nlinarith [mul_lt_mul_of_pos_right hhi2 hφ0]
    have eA1 : ⌊u + φ⌋ = (0 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eA3 : ⌊u + 3 * φ⌋ = (2 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eB2 : ⌊u - 2 * φ⌋ = (-2 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eB1 : ⌊u - φ⌋ = (-1 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hc' : c = (-1 : ℤ) := by rw [hc, eB2, eB1, eA1]; norm_num
    subst hc'
    have eD0 : ⌊(((-1 : ℤ) : ℝ)) * φ - u - u * φ⌋ = (-1 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eD1 : ⌊(((-1 : ℤ) : ℝ) + 1) * φ - u - u * φ⌋ = (-1 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eD3 : ⌊(((-1 : ℤ) : ℝ) + 3) * φ - u - u * φ⌋ = (0 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [eA1, eA3, eD0, eD1, eD3]; norm_num
  rcases lt_or_gt_of_ne n3 with hhi3 | hlo4
  · have pl' : 2 - 3 * φ < u * φ := by nlinarith [mul_lt_mul_of_pos_right hlo3 hφ0]
    have ph' : u * φ < 2 * φ - 1 := by nlinarith [mul_lt_mul_of_pos_right hhi3 hφ0]
    have eA1 : ⌊u + φ⌋ = (0 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eA3 : ⌊u + 3 * φ⌋ = (2 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eB2 : ⌊u - 2 * φ⌋ = (-1 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eB1 : ⌊u - φ⌋ = (-1 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hc' : c = (0 : ℤ) := by rw [hc, eB2, eB1, eA1]; norm_num
    subst hc'
    have eD0 : ⌊(((0 : ℤ) : ℝ)) * φ - u - u * φ⌋ = (-1 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eD1 : ⌊(((0 : ℤ) : ℝ) + 1) * φ - u - u * φ⌋ = (0 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eD3 : ⌊(((0 : ℤ) : ℝ) + 3) * φ - u - u * φ⌋ = (1 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [eA1, eA3, eD0, eD1, eD3]; norm_num
  rcases lt_or_gt_of_ne n4 with hhi4 | hlo5
  · have pl' : 2 * φ - 1 < u * φ := by nlinarith [mul_lt_mul_of_pos_right hlo4 hφ0]
    have ph' : u * φ < 1 - φ := by nlinarith [mul_lt_mul_of_pos_right hhi4 hφ0]
    have eA1 : ⌊u + φ⌋ = (1 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eA3 : ⌊u + 3 * φ⌋ = (2 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eB2 : ⌊u - 2 * φ⌋ = (-1 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eB1 : ⌊u - φ⌋ = (-1 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hc' : c = (-1 : ℤ) := by rw [hc, eB2, eB1, eA1]; norm_num
    subst hc'
    have eD0 : ⌊(((-1 : ℤ) : ℝ)) * φ - u - u * φ⌋ = (-2 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eD1 : ⌊(((-1 : ℤ) : ℝ) + 1) * φ - u - u * φ⌋ = (-1 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eD3 : ⌊(((-1 : ℤ) : ℝ) + 3) * φ - u - u * φ⌋ = (0 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [eA1, eA3, eD0, eD1, eD3]; norm_num
  · have hhi5 := hu1
    have pl' : 1 - φ < u * φ := by nlinarith [mul_lt_mul_of_pos_right hlo5 hφ0]
    have ph' : u * φ < φ := by nlinarith [mul_lt_mul_of_pos_right hhi5 hφ0]
    have eA1 : ⌊u + φ⌋ = (1 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eA3 : ⌊u + 3 * φ⌋ = (2 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eB2 : ⌊u - 2 * φ⌋ = (-1 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eB1 : ⌊u - φ⌋ = (0 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hc' : c = (0 : ℤ) := by rw [hc, eB2, eB1, eA1]; norm_num
    subst hc'
    have eD0 : ⌊(((0 : ℤ) : ℝ)) * φ - u - u * φ⌋ = (-2 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eD1 : ⌊(((0 : ℤ) : ℝ) + 1) * φ - u - u * φ⌋ = (-1 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have eD3 : ⌊(((0 : ℤ) : ℝ) + 3) * φ - u - u * φ⌋ = (0 : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [eA1, eA3, eD0, eD1, eD3]; norm_num

noncomputable def F (k : ℝ) : ℤ := 2 + ⌊k * phi⌋ + ⌊(k + 1) * phi⌋ - ⌊(k + 3) * phi⌋

lemma glue (n : ℕ) (hn : 3 ≤ n) : F n + F ((F ((n : ℝ) - 2) : ℤ) : ℝ) = n := by
  have h2 := phi_sq
  have hl := phi_lo
  have hh := phi_hi
  set x : ℝ := (n : ℝ) * phi with hx
  set G : ℤ := ⌊x⌋ with hG
  clear_value G
  set u : ℝ := x - G with hu
  have hu0' : 0 ≤ u := by rw [hu, hG]; linarith [Int.floor_le x]
  have hu1 : u < 1 := by rw [hu, hG]; linarith [Int.lt_floor_add_one x]
  have key : ∀ (p q : ℤ), u = p + q * phi → (n : ℤ) = q := by
    intro p q h
    have h' : ((((n : ℤ) - q : ℤ) : ℝ)) * phi = ((G + p : ℤ) : ℝ) := by
      push_cast
      rw [hu, hx] at h
      linarith
    have := irr _ _ h'
    omega
  have hu0 : 0 < u := lt_of_le_of_ne hu0' (fun h => by
    have := key 0 0 (by rw [← h]; simp)
    omega)
  have n1 : u ≠ 2 - 3 * phi := fun h => by
    have := key 2 (-3) (by rw [h]; push_cast; ring)
    omega
  have n2 : u ≠ 2 * phi - 1 := fun h => by
    have := key (-1) 2 (by rw [h]; push_cast; ring)
    omega
  have n3 : u ≠ 1 - phi := fun h => by
    have := key 1 (-1) (by rw [h]; push_cast; ring)
    omega
  have n4 : u ≠ phi := fun h => by
    have := key 0 1 (by rw [h]; push_cast; ring)
    omega
  have f1 : ⌊((n : ℝ) + 1) * phi⌋ = ⌊u + phi⌋ + G := by
    rw [← Int.floor_add_intCast]; congr 1; rw [hu, hx]; ring
  have f3 : ⌊((n : ℝ) + 3) * phi⌋ = ⌊u + 3 * phi⌋ + G := by
    rw [← Int.floor_add_intCast]; congr 1; rw [hu, hx]; ring
  have g0 : ⌊((n : ℝ) - 2) * phi⌋ = ⌊u - 2 * phi⌋ + G := by
    rw [← Int.floor_add_intCast]; congr 1; rw [hu, hx]; ring
  have g1 : ⌊((n : ℝ) - 2 + 1) * phi⌋ = ⌊u - phi⌋ + G := by
    rw [← Int.floor_add_intCast]; congr 1; rw [hu, hx]; ring
  have g3 : ⌊((n : ℝ) - 2 + 3) * phi⌋ = ⌊u + phi⌋ + G := by
    rw [← Int.floor_add_intCast]; congr 1; rw [hu, hx]; ring
  set c : ℤ := 2 + ⌊u - 2 * phi⌋ + ⌊u - phi⌋ - ⌊u + phi⌋ with hc
  clear_value c
  have hm : F ((n : ℝ) - 2) = G + c := by
    unfold F; rw [g0, g1, g3, hc]; ring
  have e : (G : ℝ) = (n : ℝ) * phi - u := by rw [hu, hx]; ring
  have hGphi : (G : ℝ) * phi = n - G - u - u * phi := by
    linear_combination (phi + 1) * e + (n : ℝ) * h2
  have m0 : ⌊((G + c : ℤ) : ℝ) * phi⌋ = ⌊(c : ℝ) * phi - u - u * phi⌋ + ((n : ℤ) - G) := by
    rw [show ((G + c : ℤ) : ℝ) * phi = ((c : ℝ) * phi - u - u * phi) + (((n : ℤ) - G : ℤ) : ℝ) by
      push_cast; linear_combination hGphi, Int.floor_add_intCast]
  have m1 : ⌊(((G + c : ℤ) : ℝ) + 1) * phi⌋ =
      ⌊((c : ℝ) + 1) * phi - u - u * phi⌋ + ((n : ℤ) - G) := by
    rw [show (((G + c : ℤ) : ℝ) + 1) * phi = (((c : ℝ) + 1) * phi - u - u * phi) +
      (((n : ℤ) - G : ℤ) : ℝ) by push_cast; linear_combination hGphi, Int.floor_add_intCast]
  have m3 : ⌊(((G + c : ℤ) : ℝ) + 3) * phi⌋ =
      ⌊((c : ℝ) + 3) * phi - u - u * phi⌋ + ((n : ℤ) - G) := by
    rw [show (((G + c : ℤ) : ℝ) + 3) * phi = (((c : ℝ) + 3) * phi - u - u * phi) +
      (((n : ℤ) - G : ℤ) : ℝ) by push_cast; linear_combination hGphi, Int.floor_add_intCast]
  have hcore := core phi u h2 hl hh hu0 hu1 n1 n2 n3 n4 c hc
  rw [hm]
  unfold F
  rw [f1, f3, m0, m1, m3]
  linarith

lemma aAux_eq (n : ℕ) (h : 3 ≤ n) : (aAux n).val = n - (aAux (aAux (n - 2)).val).val := by
  rw [aAux, Nat.strongRec]
  simp only [dif_neg (show n ≠ 0 by omega), dif_neg (show ¬ n ≤ 2 by omega)]
  rfl

lemma a_small (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 2) : a n = 1 := by
  unfold a
  rw [aAux, Nat.strongRec]
  simp only [dif_neg (show n ≠ 0 by omega), dif_pos h2]

lemma a_le (n : ℕ) : a n ≤ n := (aAux n).property

lemma a_rec (n : ℕ) (h : 3 ≤ n) : a n = n - a (a (n - 2)) := aAux_eq n h

lemma a_pos (n : ℕ) (h : 1 ≤ n) : 1 ≤ a n := by
  rcases (show n ≤ 2 ∨ 3 ≤ n by omega) with h2 | h2
  · rw [a_small n h h2]
  · rw [a_rec n h2]
    have := a_le (a (n - 2))
    have := a_le (n - 2)
    omega

lemma F1 : F ((1 : ℕ) : ℝ) = 1 := by
  have hl := phi_lo
  have hh := phi_hi
  unfold F
  push_cast
  have e0 : ⌊(1 : ℝ) * phi⌋ = 0 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have e1 : ⌊((1 : ℝ) + 1) * phi⌋ = 1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have e3 : ⌊((1 : ℝ) + 3) * phi⌋ = 2 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  rw [e0, e1, e3]; norm_num

lemma F2 : F ((2 : ℕ) : ℝ) = 1 := by
  have hl := phi_lo
  have hh := phi_hi
  unfold F
  push_cast
  have e0 : ⌊(2 : ℝ) * phi⌋ = 1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have e1 : ⌊((2 : ℝ) + 1) * phi⌋ = 1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have e3 : ⌊((2 : ℝ) + 3) * phi⌋ = 3 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  rw [e0, e1, e3]; norm_num

lemma allF : ∀ n : ℕ, 1 ≤ n → (a n : ℤ) = F n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h3
    · rw [a_small 1 le_rfl (by norm_num), F1]; rfl
    · rw [a_small 2 (by norm_num) le_rfl, F2]; rfl
    · have hle1 := a_le (n - 2)
      have hpos := a_pos (n - 2) (by omega)
      have ih1 := ih (n - 2) (by omega) (by omega)
      have ih2 := ih (a (n - 2)) (by omega) hpos
      have hle2 := a_le (a (n - 2))
      have g := glue n h3
      have cast1 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [cast1] at ih1
      have cast2 : ((a (n - 2) : ℕ) : ℝ) = ((F ((n : ℝ) - 2) : ℤ) : ℝ) := by
        rw [← ih1]; norm_cast
      rw [cast2] at ih2
      rw [a_rec n h3, Nat.cast_sub (by omega), ih2]
      linarith

end HB135414

theorem OMA.solution : type_of% @OMA.S_oeis_a135414.main := by
  intro n hn
  exact HB135414.allF n hn
