import OMAStatements.S_oeis_a195572
import Mathlib

open OMA.S_oeis_a195572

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

theorem num_of (h p q : ℤ) (hp : 0 < p) (hq : 0 < q) (hc : IsCoprime h (p * q)) (k : ℚ)
    (hk : k = (h : ℚ) / ((p * q : ℤ) : ℚ)) : k.num = h := by
  rw [hk]
  apply Rat.num_div_eq_of_coprime (by positivity)
  exact Int.isCoprime_iff_gcd_eq_one.mp hc

theorem num_oo (p q : ℤ) (hp : 0 < p) (hq : 0 < q) (hc : IsCoprime p q) (h2 : p % 2 = 1) (h3 : q % 2 = 1) :
    2 * (((p : ℚ) ^ 2 - (q : ℚ) ^ 2) / (2 * (p : ℚ) * (q : ℚ))).num = p ^ 2 - q ^ 2 := by
  obtain ⟨a, rfl⟩ : ∃ a, p = 2 * a + 1 := ⟨p / 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = 2 * b + 1 := ⟨q / 2, by omega⟩
  set h : ℤ := 2 * a ^ 2 + 2 * a - 2 * b ^ 2 - 2 * b with hh
  have e2 : (2 * a + 1) ^ 2 - (2 * b + 1) ^ 2 = 2 * h := by rw [hh]; ring
  obtain ⟨c1, c2⟩ := cop_sq _ _ hc
  rw [e2] at c1 c2
  have hc' : IsCoprime h ((2 * a + 1) * (2 * b + 1)) :=
    IsCoprime.mul_right c1.of_mul_left_right c2.of_mul_left_right
  rw [e2, num_of h _ _ hp hq hc' _ ?_]
  rw [hh]
  push_cast
  have : (2 * (a : ℚ) + 1) ≠ 0 := by
    have : (0 : ℚ) < 2 * a + 1 := by exact_mod_cast hp
    exact this.ne'
  have : (2 * (b : ℚ) + 1) ≠ 0 := by
    have : (0 : ℚ) < 2 * b + 1 := by exact_mod_cast hq
    exact this.ne'
  field_simp
  ring

theorem num_eo (p q : ℤ) (hp : 0 < p) (hq : 0 < q) (hc : IsCoprime p q) (h2 : (p + q) % 2 = 1) :
    (((p : ℚ) ^ 2 - (q : ℚ) ^ 2) / (2 * (p : ℚ) * (q : ℚ))).num = p ^ 2 - q ^ 2 := by
  obtain ⟨c1, c2⟩ := cop_sq _ _ hc
  have c3 : IsCoprime (p ^ 2 - q ^ 2) 2 := by
    obtain ⟨t, ht⟩ : ∃ t, p ^ 2 - q ^ 2 = 2 * t + 1 := by
      have : p ^ 2 - q ^ 2 = (p + q) * (p - q) := by ring
      rw [this]
      obtain ⟨s, hs⟩ : ∃ s, p + q = 2 * s + 1 := ⟨(p + q) / 2, by omega⟩
      have hpq : p - q = 2 * s + 1 - 2 * q := by omega
      rw [hs, hpq]
      exact ⟨2 * s ^ 2 + 2 * s - 2 * s * q - q, by ring⟩
    rw [ht]
    exact ⟨1, -t, by ring⟩
  have hc' : IsCoprime (p ^ 2 - q ^ 2) ((2 * p) * q) := IsCoprime.mul_right (IsCoprime.mul_right c3 c1) c2
  have h2pos : 0 < 2 * p := by omega
  have := num_of (p ^ 2 - q ^ 2) (2 * p) q h2pos hq hc' (((p : ℚ) ^ 2 - (q : ℚ) ^ 2) / (2 * (p : ℚ) * (q : ℚ)))
    (by push_cast; ring)
  exact this

def A1 (m : ℕ) : ℤ := P (3 * m)
def A2 (m : ℕ) : ℤ := Q (3 * m)
def B1 (m : ℕ) : ℤ := P (3 * m + 1)
def B2 (m : ℕ) : ℤ := Q (3 * m + 1)

theorem hP (k : ℕ) : P (k + 2) = c (k + 1) * P (k + 1) + P k := rfl
theorem hQ (k : ℕ) : Q (k + 2) = c (k + 1) * Q (k + 1) + Q k := rfl
theorem c1 (m : ℕ) : c (3 * m + 1) = 4 := by
  unfold c; rw [if_neg (by omega), if_pos (by omega)]
theorem c2 (m : ℕ) : c (3 * m + 2) = 1 := by
  unfold c; rw [if_neg (by omega), if_neg (by omega)]
theorem c3 (m : ℕ) : c (3 * m + 3) = 1 := by
  unfold c; rw [if_neg (by omega), if_neg (by omega)]

theorem P2 (m : ℕ) : (P (3 * m + 2) : ℤ) = 4 * B1 m + A1 m := by
  rw [hP, c1]; simp [A1, B1]
theorem Q2 (m : ℕ) : (Q (3 * m + 2) : ℤ) = 4 * B2 m + A2 m := by
  rw [hQ, c1]; simp [A2, B2]
theorem P3 (m : ℕ) : (P (3 * m + 3) : ℤ) = 5 * B1 m + A1 m := by
  rw [show 3 * m + 3 = (3 * m + 1) + 2 by ring, hP, show 3 * m + 1 + 1 = 3 * m + 2 by ring, c2]
  push_cast; rw [P2]; simp only [B1]; ring
theorem Q3 (m : ℕ) : (Q (3 * m + 3) : ℤ) = 5 * B2 m + A2 m := by
  rw [show 3 * m + 3 = (3 * m + 1) + 2 by ring, hQ, show 3 * m + 1 + 1 = 3 * m + 2 by ring, c2]
  push_cast; rw [Q2]; simp only [B2]; ring
theorem P4 (m : ℕ) : (P (3 * m + 4) : ℤ) = 9 * B1 m + 2 * A1 m := by
  rw [show 3 * m + 4 = (3 * m + 2) + 2 by ring, hP, show 3 * m + 2 + 1 = 3 * m + 3 by ring, c3]
  push_cast; rw [P2, P3]; ring
theorem Q4 (m : ℕ) : (Q (3 * m + 4) : ℤ) = 9 * B2 m + 2 * A2 m := by
  rw [show 3 * m + 4 = (3 * m + 2) + 2 by ring, hQ, show 3 * m + 2 + 1 = 3 * m + 3 by ring, c3]
  push_cast; rw [Q2, Q3]; ring

theorem sA1 (m : ℕ) : A1 (m + 1) = 5 * B1 m + A1 m := by
  rw [← P3]; simp only [A1]; ring_nf
theorem sA2 (m : ℕ) : A2 (m + 1) = 5 * B2 m + A2 m := by
  rw [← Q3]; simp only [A2]; ring_nf
theorem sB1 (m : ℕ) : B1 (m + 1) = 9 * B1 m + 2 * A1 m := by
  rw [← P4]; simp only [B1]; ring_nf
theorem sB2 (m : ℕ) : B2 (m + 1) = 9 * B2 m + 2 * A2 m := by
  rw [← Q4]; simp only [B2]; ring_nf

theorem inv (m : ℕ) : 0 < A1 m ∧ 0 ≤ A2 m ∧ 0 < B1 m ∧ 0 < B2 m ∧ B1 m % 2 = 1 ∧ B2 m % 2 = 1 ∧
    (A1 m + A2 m) % 2 = 1 ∧ (A1 m * B2 m - A2 m * B1 m) ^ 2 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    rw [sA1, sA2, sB1, sB2]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [← h8]; ring

theorem L1 (m : ℕ) : 2 * b (3 * m + 1) = B1 m ^ 2 - B2 m ^ 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := inv m
  have hc : IsCoprime (B1 m) (B2 m) :=
    ⟨-((A1 m * B2 m - A2 m * B1 m) * A2 m), (A1 m * B2 m - A2 m * B1 m) * A1 m, by
      linear_combination h8⟩
  have := num_oo (B1 m) (B2 m) h3 h4 hc h5 h6
  simp only [B1, B2, Int.cast_natCast] at this
  exact this

theorem L2 (m : ℕ) : b (3 * m + 2) = (4 * B1 m + A1 m) ^ 2 - (4 * B2 m + A2 m) ^ 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := inv m
  have hc : IsCoprime (4 * B1 m + A1 m) (4 * B2 m + A2 m) :=
    ⟨(A1 m * B2 m - A2 m * B1 m) * B2 m, -((A1 m * B2 m - A2 m * B1 m) * B1 m), by
      linear_combination h8⟩
  have := num_eo _ _ (by omega) (by omega) hc (by omega)
  rw [← P2, ← Q2] at this
  simp only [Int.cast_natCast] at this
  rw [← P2, ← Q2]
  exact this

theorem L3 (m : ℕ) : b (3 * m + 3) = (5 * B1 m + A1 m) ^ 2 - (5 * B2 m + A2 m) ^ 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := inv m
  have hc : IsCoprime (5 * B1 m + A1 m) (5 * B2 m + A2 m) :=
    ⟨(A1 m * B2 m - A2 m * B1 m) * B2 m, -((A1 m * B2 m - A2 m * B1 m) * B1 m), by
      linear_combination h8⟩
  have := num_eo _ _ (by omega) (by omega) hc (by omega)
  rw [← P3, ← Q3] at this
  simp only [Int.cast_natCast] at this
  rw [← P3, ← Q3]
  exact this

theorem rec3 (m : ℕ) :
    b (3 * m + 1 + 9) = 101 * b (3 * m + 1 + 6) + 101 * b (3 * m + 1 + 3) - b (3 * m + 1) ∧
    b (3 * m + 2 + 9) = 101 * b (3 * m + 2 + 6) + 101 * b (3 * m + 2 + 3) - b (3 * m + 2) ∧
    b (3 * m + 3 + 9) = 101 * b (3 * m + 3 + 6) + 101 * b (3 * m + 3 + 3) - b (3 * m + 3) := by
  have a1 := sA1 m; have a2 := sA2 m; have b1 := sB1 m; have b2 := sB2 m
  have a1' := sA1 (m + 1); have a2' := sA2 (m + 1); have b1' := sB1 (m + 1); have b2' := sB2 (m + 1)
  have a1'' := sA1 (m + 2); have a2'' := sA2 (m + 2); have b1'' := sB1 (m + 2); have b2'' := sB2 (m + 2)
  rw [a1, b1] at a1' b1'
  rw [a2, b2] at a2' b2'
  rw [a1', b1'] at a1'' b1''
  rw [a2', b2'] at a2'' b2''
  refine ⟨?_, ?_, ?_⟩
  · have e3 := L1 (m + 3); have e2 := L1 (m + 2); have e1 := L1 (m + 1); have e0 := L1 m
    rw [show 3 * (m + 3) + 1 = 3 * m + 1 + 9 by ring] at e3
    rw [show 3 * (m + 2) + 1 = 3 * m + 1 + 6 by ring] at e2
    rw [show 3 * (m + 1) + 1 = 3 * m + 1 + 3 by ring] at e1
    rw [b1'', b2''] at e3
    rw [b1', b2'] at e2
    rw [b1, b2] at e1
    have : 2 * b (3 * m + 1 + 9) =
        2 * (101 * b (3 * m + 1 + 6) + 101 * b (3 * m + 1 + 3) - b (3 * m + 1)) := by
      rw [mul_sub, mul_add, ← mul_assoc, ← mul_assoc, mul_comm 2 101, mul_assoc, mul_assoc,
        e3, e2, e1, e0]
      ring
    linarith
  · have e3 := L2 (m + 3); have e2 := L2 (m + 2); have e1 := L2 (m + 1); have e0 := L2 m
    rw [show 3 * (m + 3) + 2 = 3 * m + 2 + 9 by ring] at e3
    rw [show 3 * (m + 2) + 2 = 3 * m + 2 + 6 by ring] at e2
    rw [show 3 * (m + 1) + 2 = 3 * m + 2 + 3 by ring] at e1
    rw [e3, e2, e1, e0, a1'', a2'', b1'', b2'', a1', a2', b1', b2', a1, a2, b1, b2]
    ring
  · have e3 := L3 (m + 3); have e2 := L3 (m + 2); have e1 := L3 (m + 1); have e0 := L3 m
    rw [show 3 * (m + 3) + 3 = 3 * m + 3 + 9 by ring] at e3
    rw [show 3 * (m + 2) + 3 = 3 * m + 3 + 6 by ring] at e2
    rw [show 3 * (m + 1) + 3 = 3 * m + 3 + 3 by ring] at e1
    rw [e3, e2, e1, e0, a1'', a2'', b1'', b2'', a1', a2', b1', b2', a1, a2, b1, b2]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a195572.main := by
  intro n hn
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 3 ∧ n = 3 * m + (r + 1) + 9 :=
    ⟨(n - 10) / 3, (n - 10) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  obtain ⟨h0, h1, h2⟩ := rec3 m
  simp only [show 3 * m + (r + 1) + 9 - 3 = 3 * m + (r + 1) + 6 by omega,
    show 3 * m + (r + 1) + 9 - 6 = 3 * m + (r + 1) + 3 by omega,
    show 3 * m + (r + 1) + 9 - 9 = 3 * m + (r + 1) by omega]
  interval_cases r
  · exact h0
  · exact h1
  · exact h2
