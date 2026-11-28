import OMAStatements.S_oeis_a195571
import Mathlib

open OMA.S_oeis_a195571

theorem s_sq : Real.sqrt 26 ^ 2 = 26 := Real.sq_sqrt (by norm_num)
theorem s_lo : 5 < Real.sqrt 26 := by
  rw [show (5 : ℝ) = Real.sqrt 25 by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
theorem s_hi : Real.sqrt 26 < 6 := by
  rw [show (6 : ℝ) = Real.sqrt 36 by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem x0v : x 0 = (1 + Real.sqrt 26) / 5 := by
  show 1 / 5 + Real.sqrt (1 + (1 / 5) ^ 2) = _
  have : Real.sqrt (1 + (1 / 5) ^ 2) = Real.sqrt 26 / 5 := by
    rw [show (1 : ℝ) + (1 / 5) ^ 2 = 26 / 25 by norm_num, Real.sqrt_div (by norm_num),
      show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this]; ring

theorem xs (k : ℕ) : x (k + 1) = 1 / (x k - ⌊x k⌋) := rfl

theorem f0 : ⌊x 0⌋ = 1 := by
  rw [x0v, Int.floor_eq_iff]; have := s_lo; have := s_hi; constructor <;> push_cast <;> linarith

theorem x1v : x 1 = (Real.sqrt 26 + 4) / 2 := by
  rw [xs, f0, x0v]
  have h1 : Real.sqrt 26 - 4 ≠ 0 := by have := s_lo; linarith
  have h2 := s_sq
  rw [show (1 + Real.sqrt 26) / 5 - ((1 : ℤ) : ℝ) = (Real.sqrt 26 - 4) / 5 by push_cast; ring,
    one_div_div, div_eq_div_iff h1 (by norm_num)]
  linear_combination (-1 : ℝ) * h2

theorem f1 : ⌊x 1⌋ = 4 := by
  rw [x1v, Int.floor_eq_iff]; have := s_lo; have := s_hi; constructor <;> push_cast <;> linarith

theorem x2v : x 2 = (Real.sqrt 26 + 4) / 5 := by
  rw [xs, f1, x1v]
  have h1 : Real.sqrt 26 - 4 ≠ 0 := by have := s_lo; linarith
  have h2 := s_sq
  rw [show (Real.sqrt 26 + 4) / 2 - ((4 : ℤ) : ℝ) = (Real.sqrt 26 - 4) / 2 by push_cast; ring,
    one_div_div, div_eq_div_iff h1 (by norm_num)]
  linear_combination (-1 : ℝ) * h2

theorem f2 : ⌊x 2⌋ = 1 := by
  rw [x2v, Int.floor_eq_iff]; have := s_lo; have := s_hi; constructor <;> push_cast <;> linarith

theorem x3v : x 3 = x 0 := by
  rw [xs, f2, x2v, x0v]
  have h1 : Real.sqrt 26 - 1 ≠ 0 := by have := s_lo; linarith
  have h2 := s_sq
  rw [show (Real.sqrt 26 + 4) / 5 - ((1 : ℤ) : ℝ) = (Real.sqrt 26 - 1) / 5 by push_cast; ring,
    one_div_div, div_eq_div_iff h1 (by norm_num)]
  linear_combination (-1 : ℝ) * h2

theorem xper (k : ℕ) : x (k + 3) = x k := by
  induction k with
  | zero => exact x3v
  | succ k ih => rw [show k + 1 + 3 = (k + 3) + 1 by ring, xs, ih, ← xs]

theorem dv (k : ℕ) : d k = if k % 3 = 1 then 4 else 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge k 3 with h | h
    · interval_cases k
      · exact f0
      · exact f1
      · exact f2
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
      have := ih j (by omega)
      unfold d at this ⊢
      rw [xper, this, show (j + 3) % 3 = j % 3 by omega]

theorem pS (k : ℕ) : p (k + 2) = d (k + 2) * p (k + 1) + p k := rfl
theorem qS (k : ℕ) : q (k + 2) = d (k + 2) * q (k + 1) + q k := rfl

theorem d0 : d 0 = 1 := by rw [dv]; rfl
theorem d1 : d 1 = 4 := by rw [dv]; rfl
theorem p0 : p 0 = 1 := by show d 0 = 1; exact d0
theorem p1 : p 1 = 5 := by show d 1 * d 0 + 1 = 5; rw [d0, d1]; norm_num
theorem q0 : q 0 = 1 := rfl
theorem q1 : q 1 = 4 := by show d 1 = 4; exact d1

theorem dge (k : ℕ) : 1 ≤ d k := by rw [dv]; split_ifs <;> norm_num

theorem det (k : ℕ) : p (k + 1) * q k - p k * q (k + 1) = (-1) ^ k := by
  induction k with
  | zero => rw [p0, p1, q0, q1]; norm_num
  | succ k ih => rw [pS, qS, pow_succ]; linear_combination (-1 : ℤ) * ih

theorem pos (k : ℕ) : (0 < p k ∧ 0 < q k) ∧ (0 < p (k + 1) ∧ 0 < q (k + 1)) := by
  induction k with
  | zero => rw [p0, p1, q0, q1]; norm_num
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [pS, qS]
    have := dge (k + 2)
    constructor <;> nlinarith [ih.1.1, ih.1.2, ih.2.1, ih.2.2]

theorem cop (k : ℕ) : IsCoprime (p k) (q k) := by
  have h := det k
  refine ⟨-(-1) ^ k * q (k + 1), (-1) ^ k * p (k + 1), ?_⟩
  have h2 : ((-1 : ℤ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  linear_combination ((-1 : ℤ) ^ k) * h + h2

theorem par (t : ℕ) : p (3 * t) % 2 = 1 ∧ q (3 * t) % 2 = 1 ∧
    ((p (3 * t + 1) % 2 = 1 ∧ q (3 * t + 1) % 2 = 0) ∨ (p (3 * t + 1) % 2 = 0 ∧ q (3 * t + 1) % 2 = 1)) := by
  induction t with
  | zero => rw [p0, q0, p1, q1]; norm_num
  | succ t ih =>
    have e2p := pS (3 * t)
    have e2q := qS (3 * t)
    have e3p := pS (3 * t + 1)
    have e3q := qS (3 * t + 1)
    have e4p := pS (3 * t + 2)
    have e4q := qS (3 * t + 2)
    have da : d (3 * t + 2) = 1 := by rw [dv, if_neg (by omega)]
    have db : d (3 * t + 1 + 2) = 1 := by rw [dv, if_neg (by omega)]
    have dc : d (3 * t + 2 + 2) = 4 := by rw [dv, if_pos (by omega)]
    rw [da] at e2p e2q
    rw [db] at e3p e3q
    rw [dc] at e4p e4q
    rw [show 3 * (t + 1) = 3 * t + 1 + 2 by ring, show 3 * t + 1 + 2 + 1 = 3 * t + 2 + 2 by ring]
    ring_nf at e2p e2q e3p e3q e4p e4q ih ⊢
    omega

theorem cop_sq (p q : ℤ) (hc : IsCoprime p q) : IsCoprime (p ^ 2 - q ^ 2) p ∧ IsCoprime (p ^ 2 - q ^ 2) q := by
  constructor
  · have h1 : IsCoprime (-(q ^ 2)) p := (hc.symm.pow_left).neg_left
    have h2 := h1.add_mul_left_left p
    have e : -(q ^ 2) + p * p = p ^ 2 - q ^ 2 := by ring
    rwa [e] at h2
  · have h1 : IsCoprime (p ^ 2) q := hc.pow_left
    have h2 := h1.add_mul_left_left (-q)
    have e : p ^ 2 + q * -q = p ^ 2 - q ^ 2 := by ring
    rwa [e] at h2

theorem den_oo (P Q : ℤ) (hP : 0 < P) (hQ : 0 < Q) (hc : IsCoprime P Q) (h1 : P % 2 = 1)
    (h2 : Q % 2 = 1) :
    (((((P : ℚ) ^ 2 - (Q : ℚ) ^ 2) / (2 * (P : ℚ) * (Q : ℚ))).den : ℕ) : ℤ) = P * Q := by
  obtain ⟨H, hH⟩ : ∃ H, P ^ 2 - Q ^ 2 = 2 * H := ⟨(P ^ 2 - Q ^ 2) / 2, by
    have : (P ^ 2 - Q ^ 2) % 2 = 0 := by
      have e : P ^ 2 - Q ^ 2 = (P - Q) * (P + Q) := by ring
      have h0 : (P - Q) % 2 = 0 := by omega
      rw [e, Int.mul_emod, h0, zero_mul]; rfl
    omega⟩
  obtain ⟨c1, c2⟩ := cop_sq P Q hc
  rw [hH] at c1 c2
  have hc' : IsCoprime H (P * Q) := IsCoprime.mul_right c1.of_mul_left_right c2.of_mul_left_right
  have e : ((P : ℚ) ^ 2 - (Q : ℚ) ^ 2) / (2 * (P : ℚ) * (Q : ℚ)) = ((H : ℤ) : ℚ) / ((P * Q : ℤ) : ℚ) := by
    have hq : ((P : ℚ) ^ 2 - (Q : ℚ) ^ 2) = 2 * (H : ℚ) := by exact_mod_cast hH
    rw [hq]
    have : (P : ℚ) ≠ 0 := by exact_mod_cast hP.ne'
    have : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ.ne'
    push_cast; field_simp
  rw [e, Rat.den_div_eq_of_coprime (by positivity) (Int.isCoprime_iff_gcd_eq_one.mp hc')]

theorem den_eo (P Q : ℤ) (hP : 0 < P) (hQ : 0 < Q) (hc : IsCoprime P Q) (h : (P + Q) % 2 = 1) :
    (((((P : ℚ) ^ 2 - (Q : ℚ) ^ 2) / (2 * (P : ℚ) * (Q : ℚ))).den : ℕ) : ℤ) = 2 * P * Q := by
  obtain ⟨c1, c2⟩ := cop_sq P Q hc
  have c3 : IsCoprime (P ^ 2 - Q ^ 2) 2 := by
    obtain ⟨t, ht⟩ : ∃ t, P ^ 2 - Q ^ 2 = 2 * t + 1 := by
      have e : P ^ 2 - Q ^ 2 = (P + Q) * (P - Q) := by ring
      have h0 : (P - Q) % 2 = 1 := by omega
      have : (P ^ 2 - Q ^ 2) % 2 = 1 := by rw [e, Int.mul_emod, h, h0]; rfl
      exact ⟨(P ^ 2 - Q ^ 2) / 2, by omega⟩
    rw [ht]; exact ⟨1, -t, by ring⟩
  have hc' : IsCoprime (P ^ 2 - Q ^ 2) ((2 * P) * Q) := IsCoprime.mul_right (IsCoprime.mul_right c3 c1) c2
  have e : ((P : ℚ) ^ 2 - (Q : ℚ) ^ 2) / (2 * (P : ℚ) * (Q : ℚ)) =
      ((P ^ 2 - Q ^ 2 : ℤ) : ℚ) / ((2 * P * Q : ℤ) : ℚ) := by push_cast; ring
  rw [e, Rat.den_div_eq_of_coprime (by positivity) (Int.isCoprime_iff_gcd_eq_one.mp hc')]

def cf (k : ℕ) : ℤ := if k % 3 = 0 then 1 else 2

theorem aform (k : ℕ) : (a (k + 1) : ℤ) = cf k * (p k * q k) := by
  unfold a
  rw [show k + 1 - 1 = k by omega]
  obtain ⟨⟨hp, hq⟩, -⟩ := pos k
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 3 ∧ k = 3 * t + r := ⟨k / 3, k % 3, by omega, by omega⟩
  obtain ⟨h1, h2, h3⟩ := par t
  interval_cases r
  · rw [add_zero] at hp hq ⊢
    rw [den_oo _ _ hp hq (cop _) h1 h2]
    simp [cf]
  · rw [den_eo _ _ hp hq (cop _) (by omega)]
    simp only [cf, show (3 * t + 1) % 3 = 1 by omega]; norm_num; ring
  · have e2p := pS (3 * t)
    have e2q := qS (3 * t)
    have da : d (3 * t + 2) = 1 := by rw [dv, if_neg (by omega)]
    rw [da] at e2p e2q
    rw [den_eo _ _ hp hq (cop _) (by omega)]
    simp only [cf, show (3 * t + 2) % 3 = 2 by omega]; norm_num; ring

theorem PQrec (k : ℕ) : p (k + 9) * q (k + 9) =
    101 * (p (k + 6) * q (k + 6)) + 101 * (p (k + 3) * q (k + 3)) - p k * q k := by
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 3 ∧ k = 3 * t + r := ⟨k / 3, k % 3, by omega, by omega⟩
  interval_cases r
  · -- r = 0
    rw [show 3 * t + 0 + 9 = 3 * t + 9 by ring, show 3 * t + 0 + 6 = 3 * t + 6 by ring, show 3 * t + 0 + 3 = 3 * t + 3 by ring]
    have ep9 : p (3 * t + 9) = d (3 * t + 9) * p (3 * t + 8) + p (3 * t + 7) := pS (3 * t + 7)
    have eq9 : q (3 * t + 9) = d (3 * t + 9) * q (3 * t + 8) + q (3 * t + 7) := qS (3 * t + 7)
    have g9 : d (3 * t + 9) = 1 := by rw [dv, if_neg (by omega)]
    have ep8 : p (3 * t + 8) = d (3 * t + 8) * p (3 * t + 7) + p (3 * t + 6) := pS (3 * t + 6)
    have eq8 : q (3 * t + 8) = d (3 * t + 8) * q (3 * t + 7) + q (3 * t + 6) := qS (3 * t + 6)
    have g8 : d (3 * t + 8) = 1 := by rw [dv, if_neg (by omega)]
    have ep7 : p (3 * t + 7) = d (3 * t + 7) * p (3 * t + 6) + p (3 * t + 5) := pS (3 * t + 5)
    have eq7 : q (3 * t + 7) = d (3 * t + 7) * q (3 * t + 6) + q (3 * t + 5) := qS (3 * t + 5)
    have g7 : d (3 * t + 7) = 4 := by rw [dv, if_pos (by omega)]
    have ep6 : p (3 * t + 6) = d (3 * t + 6) * p (3 * t + 5) + p (3 * t + 4) := pS (3 * t + 4)
    have eq6 : q (3 * t + 6) = d (3 * t + 6) * q (3 * t + 5) + q (3 * t + 4) := qS (3 * t + 4)
    have g6 : d (3 * t + 6) = 1 := by rw [dv, if_neg (by omega)]
    have ep5 : p (3 * t + 5) = d (3 * t + 5) * p (3 * t + 4) + p (3 * t + 3) := pS (3 * t + 3)
    have eq5 : q (3 * t + 5) = d (3 * t + 5) * q (3 * t + 4) + q (3 * t + 3) := qS (3 * t + 3)
    have g5 : d (3 * t + 5) = 1 := by rw [dv, if_neg (by omega)]
    have ep4 : p (3 * t + 4) = d (3 * t + 4) * p (3 * t + 3) + p (3 * t + 2) := pS (3 * t + 2)
    have eq4 : q (3 * t + 4) = d (3 * t + 4) * q (3 * t + 3) + q (3 * t + 2) := qS (3 * t + 2)
    have g4 : d (3 * t + 4) = 4 := by rw [dv, if_pos (by omega)]
    have ep3 : p (3 * t + 3) = d (3 * t + 3) * p (3 * t + 2) + p (3 * t + 1) := pS (3 * t + 1)
    have eq3 : q (3 * t + 3) = d (3 * t + 3) * q (3 * t + 2) + q (3 * t + 1) := qS (3 * t + 1)
    have g3 : d (3 * t + 3) = 1 := by rw [dv, if_neg (by omega)]
    have ep2 : p (3 * t + 2) = d (3 * t + 2) * p (3 * t + 1) + p (3 * t) := pS (3 * t)
    have eq2 : q (3 * t + 2) = d (3 * t + 2) * q (3 * t + 1) + q (3 * t) := qS (3 * t)
    have g2 : d (3 * t + 2) = 1 := by rw [dv, if_neg (by omega)]
    rw [ep9, ep8, ep7, ep6, ep5, ep4, ep3, ep2]
    rw [eq9, eq8, eq7, eq6, eq5, eq4, eq3, eq2]
    rw [g9, g8, g7, g6, g5, g4, g3, g2]
    ring
  · -- r = 1
    rw [show 3 * t + 1 + 9 = 3 * t + 10 by ring, show 3 * t + 1 + 6 = 3 * t + 7 by ring, show 3 * t + 1 + 3 = 3 * t + 4 by ring]
    have ep10 : p (3 * t + 10) = d (3 * t + 10) * p (3 * t + 9) + p (3 * t + 8) := pS (3 * t + 8)
    have eq10 : q (3 * t + 10) = d (3 * t + 10) * q (3 * t + 9) + q (3 * t + 8) := qS (3 * t + 8)
    have g10 : d (3 * t + 10) = 4 := by rw [dv, if_pos (by omega)]
    have ep9 : p (3 * t + 9) = d (3 * t + 9) * p (3 * t + 8) + p (3 * t + 7) := pS (3 * t + 7)
    have eq9 : q (3 * t + 9) = d (3 * t + 9) * q (3 * t + 8) + q (3 * t + 7) := qS (3 * t + 7)
    have g9 : d (3 * t + 9) = 1 := by rw [dv, if_neg (by omega)]
    have ep8 : p (3 * t + 8) = d (3 * t + 8) * p (3 * t + 7) + p (3 * t + 6) := pS (3 * t + 6)
    have eq8 : q (3 * t + 8) = d (3 * t + 8) * q (3 * t + 7) + q (3 * t + 6) := qS (3 * t + 6)
    have g8 : d (3 * t + 8) = 1 := by rw [dv, if_neg (by omega)]
    have ep7 : p (3 * t + 7) = d (3 * t + 7) * p (3 * t + 6) + p (3 * t + 5) := pS (3 * t + 5)
    have eq7 : q (3 * t + 7) = d (3 * t + 7) * q (3 * t + 6) + q (3 * t + 5) := qS (3 * t + 5)
    have g7 : d (3 * t + 7) = 4 := by rw [dv, if_pos (by omega)]
    have ep6 : p (3 * t + 6) = d (3 * t + 6) * p (3 * t + 5) + p (3 * t + 4) := pS (3 * t + 4)
    have eq6 : q (3 * t + 6) = d (3 * t + 6) * q (3 * t + 5) + q (3 * t + 4) := qS (3 * t + 4)
    have g6 : d (3 * t + 6) = 1 := by rw [dv, if_neg (by omega)]
    have ep5 : p (3 * t + 5) = d (3 * t + 5) * p (3 * t + 4) + p (3 * t + 3) := pS (3 * t + 3)
    have eq5 : q (3 * t + 5) = d (3 * t + 5) * q (3 * t + 4) + q (3 * t + 3) := qS (3 * t + 3)
    have g5 : d (3 * t + 5) = 1 := by rw [dv, if_neg (by omega)]
    have ep4 : p (3 * t + 4) = d (3 * t + 4) * p (3 * t + 3) + p (3 * t + 2) := pS (3 * t + 2)
    have eq4 : q (3 * t + 4) = d (3 * t + 4) * q (3 * t + 3) + q (3 * t + 2) := qS (3 * t + 2)
    have g4 : d (3 * t + 4) = 4 := by rw [dv, if_pos (by omega)]
    have ep3 : p (3 * t + 3) = d (3 * t + 3) * p (3 * t + 2) + p (3 * t + 1) := pS (3 * t + 1)
    have eq3 : q (3 * t + 3) = d (3 * t + 3) * q (3 * t + 2) + q (3 * t + 1) := qS (3 * t + 1)
    have g3 : d (3 * t + 3) = 1 := by rw [dv, if_neg (by omega)]
    rw [ep10, ep9, ep8, ep7, ep6, ep5, ep4, ep3]
    rw [eq10, eq9, eq8, eq7, eq6, eq5, eq4, eq3]
    rw [g10, g9, g8, g7, g6, g5, g4, g3]
    ring
  · -- r = 2
    rw [show 3 * t + 2 + 9 = 3 * t + 11 by ring, show 3 * t + 2 + 6 = 3 * t + 8 by ring, show 3 * t + 2 + 3 = 3 * t + 5 by ring]
    have ep11 : p (3 * t + 11) = d (3 * t + 11) * p (3 * t + 10) + p (3 * t + 9) := pS (3 * t + 9)
    have eq11 : q (3 * t + 11) = d (3 * t + 11) * q (3 * t + 10) + q (3 * t + 9) := qS (3 * t + 9)
    have g11 : d (3 * t + 11) = 1 := by rw [dv, if_neg (by omega)]
    have ep10 : p (3 * t + 10) = d (3 * t + 10) * p (3 * t + 9) + p (3 * t + 8) := pS (3 * t + 8)
    have eq10 : q (3 * t + 10) = d (3 * t + 10) * q (3 * t + 9) + q (3 * t + 8) := qS (3 * t + 8)
    have g10 : d (3 * t + 10) = 4 := by rw [dv, if_pos (by omega)]
    have ep9 : p (3 * t + 9) = d (3 * t + 9) * p (3 * t + 8) + p (3 * t + 7) := pS (3 * t + 7)
    have eq9 : q (3 * t + 9) = d (3 * t + 9) * q (3 * t + 8) + q (3 * t + 7) := qS (3 * t + 7)
    have g9 : d (3 * t + 9) = 1 := by rw [dv, if_neg (by omega)]
    have ep8 : p (3 * t + 8) = d (3 * t + 8) * p (3 * t + 7) + p (3 * t + 6) := pS (3 * t + 6)
    have eq8 : q (3 * t + 8) = d (3 * t + 8) * q (3 * t + 7) + q (3 * t + 6) := qS (3 * t + 6)
    have g8 : d (3 * t + 8) = 1 := by rw [dv, if_neg (by omega)]
    have ep7 : p (3 * t + 7) = d (3 * t + 7) * p (3 * t + 6) + p (3 * t + 5) := pS (3 * t + 5)
    have eq7 : q (3 * t + 7) = d (3 * t + 7) * q (3 * t + 6) + q (3 * t + 5) := qS (3 * t + 5)
    have g7 : d (3 * t + 7) = 4 := by rw [dv, if_pos (by omega)]
    have ep6 : p (3 * t + 6) = d (3 * t + 6) * p (3 * t + 5) + p (3 * t + 4) := pS (3 * t + 4)
    have eq6 : q (3 * t + 6) = d (3 * t + 6) * q (3 * t + 5) + q (3 * t + 4) := qS (3 * t + 4)
    have g6 : d (3 * t + 6) = 1 := by rw [dv, if_neg (by omega)]
    have ep5 : p (3 * t + 5) = d (3 * t + 5) * p (3 * t + 4) + p (3 * t + 3) := pS (3 * t + 3)
    have eq5 : q (3 * t + 5) = d (3 * t + 5) * q (3 * t + 4) + q (3 * t + 3) := qS (3 * t + 3)
    have g5 : d (3 * t + 5) = 1 := by rw [dv, if_neg (by omega)]
    have ep4 : p (3 * t + 4) = d (3 * t + 4) * p (3 * t + 3) + p (3 * t + 2) := pS (3 * t + 2)
    have eq4 : q (3 * t + 4) = d (3 * t + 4) * q (3 * t + 3) + q (3 * t + 2) := qS (3 * t + 2)
    have g4 : d (3 * t + 4) = 4 := by rw [dv, if_pos (by omega)]
    rw [ep11, ep10, ep9, ep8, ep7, ep6, ep5, ep4]
    rw [eq11, eq10, eq9, eq8, eq7, eq6, eq5, eq4]
    rw [g11, g10, g9, g8, g7, g6, g5, g4]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a195571.main := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 10 := ⟨n - 10, by omega⟩
  rw [show j + 10 - 3 = j + 6 + 1 by omega, show j + 10 - 6 = j + 3 + 1 by omega,
    show j + 10 - 9 = j + 1 by omega, show j + 10 = j + 9 + 1 by omega, aform, aform, aform, aform,
    PQrec]
  have c1 : cf (j + 9) = cf j := by simp only [cf, show (j + 9) % 3 = j % 3 by omega]
  have c2 : cf (j + 6) = cf j := by simp only [cf, show (j + 6) % 3 = j % 3 by omega]
  have c3 : cf (j + 3) = cf j := by simp only [cf, show (j + 3) % 3 = j % 3 by omega]
  rw [c1, c2, c3]
  ring
