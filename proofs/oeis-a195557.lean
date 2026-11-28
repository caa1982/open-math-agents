import OMAStatements.S_oeis_a195557
import Mathlib

open OMA.S_oeis_a195557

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

def U1 (k : ℕ) : ℤ := (block k).1.1
def U2 (k : ℕ) : ℤ := (block k).1.2
def V1 (k : ℕ) : ℤ := (block k).2.1.1
def V2 (k : ℕ) : ℤ := (block k).2.1.2

theorem bw (k : ℕ) : (block k).2.2 = (U1 k + V1 k, U2 k + V2 k) := by
  cases k with
  | zero => rfl
  | succ k => rfl

theorem stepU1 (k : ℕ) : U1 (k + 1) = U1 k + 2 * V1 k := by
  have := bw k
  simp only [U1, V1, block, add, twice] at this ⊢
  rw [this]; ring
theorem stepU2 (k : ℕ) : U2 (k + 1) = U2 k + 2 * V2 k := by
  have := bw k
  simp only [U2, V2, block, add, twice] at this ⊢
  rw [this]; ring
theorem stepV1 (k : ℕ) : V1 (k + 1) = 3 * U1 k + 5 * V1 k := by
  have := bw k
  simp only [U1, V1, block, add, twice] at this ⊢
  rw [this]; ring
theorem stepV2 (k : ℕ) : V2 (k + 1) = 3 * U2 k + 5 * V2 k := by
  have := bw k
  simp only [U2, V2, block, add, twice] at this ⊢
  rw [this]; ring

theorem inv (k : ℕ) : 0 < U1 k ∧ 0 < U2 k ∧ 0 < V1 k ∧ 0 < V2 k ∧ U1 k % 2 = 1 ∧ U2 k % 2 = 1 ∧
    (V1 k + V2 k) % 2 = 1 ∧ (U1 k * V2 k - U2 k * V1 k) ^ 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    rw [stepU1, stepU2, stepV1, stepV2]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [← h8]; ring

theorem copU (k : ℕ) : IsCoprime (U1 k) (U2 k) := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := inv k
  exact ⟨(U1 k * V2 k - U2 k * V1 k) * V2 k, -((U1 k * V2 k - U2 k * V1 k) * V1 k), by
    linear_combination h⟩
theorem copV (k : ℕ) : IsCoprime (V1 k) (V2 k) := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := inv k
  exact ⟨-((U1 k * V2 k - U2 k * V1 k) * U2 k), (U1 k * V2 k - U2 k * V1 k) * U1 k, by
    linear_combination h⟩
theorem copW (k : ℕ) : IsCoprime (U1 k + V1 k) (U2 k + V2 k) := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := inv k
  exact ⟨-((U1 k * V2 k - U2 k * V1 k) * U2 k), (U1 k * V2 k - U2 k * V1 k) * U1 k, by
    linear_combination h⟩

theorem a0 (k : ℕ) : 2 * a (3 * k) = U1 k ^ 2 - U2 k ^ 2 := by
  have e1 : 3 * k / 3 = k := by omega
  have e2 : 3 * k % 3 = 0 := by omega
  obtain ⟨h1, h2, -, -, h5, h6, -, -⟩ := inv k
  have := num_oo (U1 k) (U2 k) h1 h2 (copU k) h5 h6
  simp only [a, conv, e1, e2, if_true]
  exact this

theorem a1 (k : ℕ) : a (3 * k + 1) = V1 k ^ 2 - V2 k ^ 2 := by
  have e1 : (3 * k + 1) / 3 = k := by omega
  have e2 : (3 * k + 1) % 3 = 1 := by omega
  obtain ⟨-, -, h3, h4, -, -, h7, -⟩ := inv k
  have := num_eo (V1 k) (V2 k) h3 h4 (copV k) h7
  simp only [a, conv, e1, e2, if_true, show (1 : ℕ) ≠ 0 by omega, if_false]
  exact this

theorem a2 (k : ℕ) : a (3 * k + 2) = (U1 k + V1 k) ^ 2 - (U2 k + V2 k) ^ 2 := by
  have e1 : (3 * k + 2) / 3 = k := by omega
  have e2 : (3 * k + 2) % 3 = 2 := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := inv k
  have := num_eo (U1 k + V1 k) (U2 k + V2 k) (by omega) (by omega) (copW k) (by omega)
  simp only [a, conv, e1, e2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, if_false, bw]
  push_cast at this ⊢
  exact this

theorem rec3 (k : ℕ) : a (3 * k + 9) = 37 * a (3 * k + 6) + 37 * a (3 * k + 3) - a (3 * k) ∧
    a (3 * k + 1 + 9) = 37 * a (3 * k + 1 + 6) + 37 * a (3 * k + 1 + 3) - a (3 * k + 1) ∧
    a (3 * k + 2 + 9) = 37 * a (3 * k + 2 + 6) + 37 * a (3 * k + 2 + 3) - a (3 * k + 2) := by
  have u1 := stepU1 k; have u2 := stepU2 k; have v1 := stepV1 k; have v2 := stepV2 k
  have u1' := stepU1 (k + 1); have u2' := stepU2 (k + 1)
  have v1' := stepV1 (k + 1); have v2' := stepV2 (k + 1)
  have u1'' := stepU1 (k + 2); have u2'' := stepU2 (k + 2)
  have v1'' := stepV1 (k + 2); have v2'' := stepV2 (k + 2)
  rw [u1, v1] at u1' v1'
  rw [u2, v2] at u2' v2'
  rw [u1', v1'] at u1'' v1''
  rw [u2', v2'] at u2'' v2''
  refine ⟨?_, ?_, ?_⟩
  · have b3 := a0 (k + 3); have b2 := a0 (k + 2); have b1 := a0 (k + 1); have b0 := a0 k
    rw [show 3 * (k + 3) = 3 * k + 9 by ring] at b3
    rw [show 3 * (k + 2) = 3 * k + 6 by ring] at b2
    rw [show 3 * (k + 1) = 3 * k + 3 by ring] at b1
    rw [u1'', u2''] at b3
    rw [u1', u2'] at b2
    rw [u1, u2] at b1
    have : 2 * a (3 * k + 9) = 2 * (37 * a (3 * k + 6) + 37 * a (3 * k + 3) - a (3 * k)) := by
      rw [mul_sub, mul_add, ← mul_assoc, ← mul_assoc, mul_comm 2 37, mul_assoc, mul_assoc, b3, b2, b1, b0]
      ring
    linarith
  · have b3 := a1 (k + 3); have b2 := a1 (k + 2); have b1 := a1 (k + 1); have b0 := a1 k
    rw [show 3 * (k + 3) + 1 = 3 * k + 1 + 9 by ring] at b3
    rw [show 3 * (k + 2) + 1 = 3 * k + 1 + 6 by ring] at b2
    rw [show 3 * (k + 1) + 1 = 3 * k + 1 + 3 by ring] at b1
    rw [b3, b2, b1, b0, v1'', v2'', v1', v2', v1, v2]
    ring
  · have b3 := a2 (k + 3); have b2 := a2 (k + 2); have b1 := a2 (k + 1); have b0 := a2 k
    rw [show 3 * (k + 3) + 2 = 3 * k + 2 + 9 by ring] at b3
    rw [show 3 * (k + 2) + 2 = 3 * k + 2 + 6 by ring] at b2
    rw [show 3 * (k + 1) + 2 = 3 * k + 2 + 3 by ring] at b1
    rw [b3, b2, b1, b0, v1'', v2'', v1', v2', v1, v2, u1'', u2'', u1', u2', u1, u2]
    ring

theorem recAll (n : ℕ) : a (n + 9) = 37 * a (n + 6) + 37 * a (n + 3) - a n := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ n = 3 * k + r := ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 3).symm⟩
  obtain ⟨h0, h1, h2⟩ := rec3 k
  interval_cases r
  · exact h0
  · exact h1
  · exact h2

theorem small : a 0 = 0 ∧ a 1 = 5 ∧ a 2 = 7 ∧ a 3 = 12 ∧ a 4 = 155 ∧ a 5 = 301 ∧ a 6 = 444 ∧
    a 7 = 5921 ∧ a 8 = 11395 := by
  have k0 : U1 0 = 1 ∧ U2 0 = 1 ∧ V1 0 = 3 ∧ V2 0 = 2 := ⟨rfl, rfl, rfl, rfl⟩
  have k1 : U1 1 = 7 ∧ U2 1 = 5 ∧ V1 1 = 18 ∧ V2 1 = 13 := by
    rw [stepU1 0, stepU2 0, stepV1 0, stepV2 0, k0.1, k0.2.1, k0.2.2.1, k0.2.2.2]; norm_num
  have k2 : U1 2 = 43 ∧ U2 2 = 31 ∧ V1 2 = 111 ∧ V2 2 = 80 := by
    rw [stepU1 1, stepU2 1, stepV1 1, stepV2 1, k1.1, k1.2.1, k1.2.2.1, k1.2.2.2]; norm_num
  have e0 := a0 0; have e1 := a1 0; have e2 := a2 0
  have e3 := a0 1; have e4 := a1 1; have e5 := a2 1
  have e6 := a0 2; have e7 := a1 2; have e8 := a2 2
  rw [k0.1, k0.2.1] at e0
  rw [k0.2.2.1, k0.2.2.2] at e1
  rw [k0.1, k0.2.1, k0.2.2.1, k0.2.2.2] at e2
  rw [k1.1, k1.2.1] at e3
  rw [k1.2.2.1, k1.2.2.2] at e4
  rw [k1.1, k1.2.1, k1.2.2.1, k1.2.2.2] at e5
  rw [k2.1, k2.2.1] at e6
  rw [k2.2.2.1, k2.2.2.2] at e7
  rw [k2.1, k2.2.1, k2.2.2.1, k2.2.2.2] at e8
  norm_num at e0 e1 e2 e3 e4 e5 e6 e7 e8
  omega

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a195557.main := by
  refine ⟨recAll, ?_⟩
  have hq : ∀ F : PowerSeries ℤ, (1 - 37 * X ^ 3 - 37 * X ^ 6 + X ^ 9) * F =
      F - C (37 : ℤ) * (F * X ^ 3) - C (37 : ℤ) * (F * X ^ 6) + F * X ^ 9 := by
    intro F; simp only [map_ofNat]; ring
  have hr : (-X * (X ^ 7 - X ^ 6 - 42 * X ^ 4 + 30 * X ^ 3 - 12 * X ^ 2 - 7 * X - 5) : PowerSeries ℤ) =
      C (5 : ℤ) * X ^ 1 + C (7 : ℤ) * X ^ 2 + C (12 : ℤ) * X ^ 3 - C (30 : ℤ) * X ^ 4
        + C (42 : ℤ) * X ^ 5 + X ^ 7 - X ^ 8 := by
    simp only [map_ofNat]; ring
  rw [hq, hr]
  ext n
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_C_mul, coeff_mk, coeff_X_pow, coeff_C]
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8⟩ := small
  by_cases hn : n < 9
  · interval_cases n <;> simp [s0, s1, s2, s3, s4, s5, s6, s7, s8]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    simp only [show m + 9 - 3 = m + 6 by omega, show m + 9 - 6 = m + 3 by omega,
      show m + 9 - 9 = m by omega, show 3 ≤ m + 9 by omega, show 6 ≤ m + 9 by omega,
      show 9 ≤ m + 9 by omega, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega,
      show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show 1 ≤ m + 9 by omega,
      show 2 ≤ m + 9 by omega, show 4 ≤ m + 9 by omega, show 5 ≤ m + 9 by omega,
      show m + 8 ≠ 0 by omega, show m + 7 ≠ 0 by omega, show m + 6 ≠ 0 by omega,
      show m + 5 ≠ 0 by omega, show m + 4 ≠ 0 by omega, if_true,
      show m + 9 ≠ 7 by omega, show m + 9 ≠ 8 by omega, if_false, recAll m]
    ring
