import OMAStatements.S_mo_258499
import Mathlib

open OMA.S_mo_258499

theorem hv_m0 (n : ℕ) (p : ℝ) : ∑ j ∈ Finset.range (n + 1), binomialMass n j p = 1 := by
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum ℝ n)
  simpa [Polynomial.eval_finset_sum, bernsteinPolynomial, binomialMass] using h

theorem hv_m1 (n : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (n + 1), (j : ℝ) * binomialMass n j p = n * p := by
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum_smul ℝ n)
  simpa [Polynomial.eval_finset_sum, bernsteinPolynomial, binomialMass, mul_assoc] using h

theorem hv_te (n k : ℕ) (p q A B C : ℝ) :
    trainingExpectation n k p q (fun j l => A + B * j + C * l) =
      A + B * (k * p) + C * (((n - k : ℕ) : ℝ) * q) := by
  unfold trainingExpectation
  have h1 : ∀ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (n - k + 1),
      binomialMass k j p * binomialMass (n - k) l q * (A + B * j + C * l) =
      binomialMass k j p * (A + B * j) * (∑ l ∈ Finset.range (n - k + 1), binomialMass (n - k) l q)
        + binomialMass k j p * C *
          (∑ l ∈ Finset.range (n - k + 1), (l : ℝ) * binomialMass (n - k) l q) := by
    intro j _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  rw [Finset.sum_congr rfl h1]
  simp only [hv_m0, hv_m1, mul_one]
  have h2 : ∀ j ∈ Finset.range (k + 1), binomialMass k j p * (A + B * j) +
      binomialMass k j p * C * (((n - k : ℕ) : ℝ) * q) =
      (A + C * (((n - k : ℕ) : ℝ) * q)) * binomialMass k j p + B * ((j : ℝ) * binomialMass k j p) := by
    intro j _; ring
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv_m0,
    hv_m1]
  ring

theorem hv_te_congr (n k : ℕ) (p q : ℝ) (f g : ℕ → ℕ → ℝ)
    (h : ∀ j ≤ k, ∀ l ≤ n - k, f j l = g j l) :
    trainingExpectation n k p q f = trainingExpectation n k p q g := by
  unfold trainingExpectation
  refine Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun l hl => ?_))
  rw [h j (by simp at hj; omega) l (by simp at hl; omega)]

theorem hv_loss (p a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : coinLoss p a = p + (1 - 2 * p) * a := by
  unfold coinLoss
  rw [abs_of_nonpos (by linarith), abs_of_nonneg h0]; ring

theorem hv_pool (n k : ℕ) (hk : 0 < k) (hkn : k < n) (p q z : ℝ) :
    pooledRisk n k p q z = (z * p + (1 - z) * q) + (1 - 2 * (z * p + (1 - z) * q)) *
      ((k : ℝ) / n * p + (1 - (k : ℝ) / n) * q) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold pooledRisk
  rw [hv_te_congr n k p q _ (fun j l => (z * p + (1 - z) * q) +
    ((1 - 2 * (z * p + (1 - z) * q)) / n) * j + ((1 - 2 * (z * p + (1 - z) * q)) / n) * l)]
  · rw [hv_te, Nat.cast_sub hkn.le]
    field_simp
    ring
  · intro j hj l hl
    have hjl : ((j + l : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : j + l ≤ n)
    rw [hv_loss _ _ (by positivity) ((div_le_one hn).2 hjl)]
    push_cast
    ring

theorem hv_sel (n k : ℕ) (hk : 0 < k) (hkn : k < n) (p q z : ℝ) :
    selectorRisk n k p q z = z * (p + (1 - 2 * p) * p) + (1 - z) * (q + (1 - 2 * q) * q) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hnk : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  unfold selectorRisk
  rw [hv_te_congr n k p q _ (fun j l => (z * p + (1 - z) * q) +
    (z * (1 - 2 * p) / k) * j + ((1 - z) * (1 - 2 * q) / ((n - k : ℕ) : ℝ)) * l)]
  · rw [hv_te]
    field_simp
    ring
  · intro j hj l hl
    have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
    have hl' : (l : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hl
    rw [hv_loss _ _ (by positivity) ((div_le_one hk').2 hj'),
      hv_loss _ _ (by positivity) ((div_le_one hnk).2 hl')]
    field_simp
    ring

theorem hv_diff (n k : ℕ) (hk : 0 < k) (hkn : k < n) (p q z : ℝ) :
    pooledRisk n k p q z - selectorRisk n k p q z =
      2 * z * (1 - z) * (p - q)^2 +
        ((k : ℝ) / n - z) * (p - q) * (1 - 2 * (z * p + (1 - z) * q)) := by
  rw [hv_pool n k hk hkn, hv_sel n k hk hkn]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_258499.main := by
  refine ⟨fun n k hk hkn p q z _ _ _ => hv_diff n k hk hkn p q z, ?_⟩
  intro n k hk hkn
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr0 : 0 < (k : ℝ) / n := div_pos (by exact_mod_cast hk) hn
  have hr1 : (k : ℝ) / n < 1 := (div_lt_one hn).2 (by exact_mod_cast hkn)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨p, _, q, _, hlt⟩ h2
    have hd := hv_diff n k hk hkn p q (1 / 2)
    have hr : (k : ℝ) / n = 1 / 2 := by
      rw [div_eq_iff hn.ne']
      have : ((2 * k : ℕ) : ℝ) = n := by exact_mod_cast h2
      push_cast at this; linarith
    rw [hr] at hd
    nlinarith [sq_nonneg (p - q)]
  · intro h2
    set r := (k : ℝ) / n with hrdef
    have hr : r ≠ 1 / 2 := by
      intro h
      apply h2
      have : (k : ℝ) = n / 2 := by rw [hrdef, div_eq_iff hn.ne'] at h; linarith
      have : ((2 * k : ℕ) : ℝ) = n := by push_cast; linarith
      exact_mod_cast this
    have hne : 0 < (r - 1 / 2) ^ 2 := by
      have : r - 1 / 2 ≠ 0 := sub_ne_zero.2 hr
      positivity
    refine ⟨1 / 4 - (r - 1 / 2) / 4, ⟨by linarith, by linarith⟩,
      1 / 4 + (r - 1 / 2) / 4, ⟨by linarith, by linarith⟩, ?_⟩
    have hd := hv_diff n k hk hkn (1 / 4 - (r - 1 / 2) / 4) (1 / 4 + (r - 1 / 2) / 4) (1 / 2)
    rw [← hrdef] at hd
    nlinarith
  · refine ⟨1, ⟨by norm_num, by norm_num⟩, 0, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hd := hv_diff n k hk hkn 1 0 (1 / 2)
    nlinarith
