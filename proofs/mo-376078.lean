import OMAStatements.S_mo_376078
import Mathlib

open OMA.S_mo_376078

namespace HV22M376078

lemma Kc {η c : ℝ} (hη : 0 < η) (h8 : η ≤ 1 / 8) (hc : η ≤ c) :
    η ^ c * (1 + η ^ 2) ≤ 1 := by
  rw [Real.rpow_def_of_pos hη]
  have hlog : Real.log η ≤ η - 1 := Real.log_le_sub_one_of_pos hη
  have h1 : Real.exp (Real.log η * c) ≤ Real.exp (-(7 / 8 * η)) := by
    apply Real.exp_le_exp.2
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : Real.log η + 7 / 8 ≤ 0)
      (by linarith : (0 : ℝ) ≤ c)]
  have h2 : 1 + η ^ 2 ≤ Real.exp (7 / 8 * η) := by
    have := Real.add_one_le_exp (7 / 8 * η); nlinarith
  have h3 : Real.exp (-(7 / 8 * η)) * Real.exp (7 / 8 * η) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp (Real.log η * c) * (1 + η ^ 2)
      ≤ Real.exp (-(7 / 8 * η)) * Real.exp (7 / 8 * η) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 1 := h3

lemma L2 {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (hε1 : ε ≤ 1) (h : η ≤ ε / 8) :
    (1 / 2 : ℝ) ^ (ε / 2) * (1 + 4 * η ^ 2) ≤ 1 := by
  rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv]
  have hl := Real.log_two_gt_d9
  have h4 : 4 * η ^ 2 ≤ ε / 16 := by nlinarith
  have h2 : 1 + 4 * η ^ 2 ≤ Real.exp (Real.log 2 * (ε / 2)) := by
    have := Real.add_one_le_exp (Real.log 2 * (ε / 2))
    nlinarith [mul_le_mul_of_nonneg_right hl.le hε.le]
  have h3 : Real.exp (-Real.log 2 * (ε / 2)) * Real.exp (Real.log 2 * (ε / 2)) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  calc Real.exp (-Real.log 2 * (ε / 2)) * (1 + 4 * η ^ 2)
      ≤ Real.exp (-Real.log 2 * (ε / 2)) * Real.exp (Real.log 2 * (ε / 2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 1 := h3

lemma powconv {η : ℝ} (hη : 0 < η) (α : ℕ) (t c : ℝ) (ht : 2 * t = c) :
    (η ^ (2 * α)) ^ t = (η ^ c) ^ α := by
  rw [← Real.rpow_natCast η (2 * α), ← Real.rpow_mul hη.le, ← Real.rpow_natCast (η ^ c) α,
    ← Real.rpow_mul hη.le]
  congr 1; push_cast; rw [← ht]; ring

end HV22M376078

theorem OMA.solution : type_of% @OMA.S_mo_376078.main := by
  refine ⟨?_, ?_⟩
  · intro η ε hη hη1 hε hε1
    set α : ℕ := ⌈2 / η⌉₊ with hα
    set d : ℝ := η ^ (2 * α) with hd
    set P : ℝ := (1 + η ^ 2) ^ α with hPdef
    have hdpos : 0 < d := by positivity
    have hP1 : 1 ≤ P := one_le_pow₀ (by nlinarith)
    have hPpos : 0 < P := by linarith
    have h3 : η ^ 3 < 1 := pow_lt_one₀ hη.le hη1 (by norm_num)
    have hr0 : 0 ≤ (1 - η ^ 3) / P := div_nonneg (by linarith) hPpos.le
    have hr1 : (1 - η ^ 3) / P ≤ 1 := by
      rw [div_le_one hPpos]; nlinarith [pow_pos hη 3]
    refine ⟨d, α, fun k => if k = α then d * ((1 - η ^ 3) / P) else 0, 0, hdpos, ?_, le_rfl,
      ?_, ?_, ?_, ?_⟩
    · rw [pow_add]
      have : η ^ 2 < 1 := pow_lt_one₀ hη.le hη1 (by norm_num)
      nlinarith
    · apply tendsto_const_nhds.congr'
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      exact ⟨α + 1, fun k hk => (if_neg (by omega : k ≠ α)).symm⟩
    · intro k
      by_cases hk : k = α
      · subst hk
        simp only [if_true, zero_sub, abs_neg]
        rw [abs_of_nonneg (mul_nonneg hdpos.le hr0)]
        have hcl : 2 / η ≤ (α : ℝ) := Nat.le_ceil _
        have hαη : 2 ≤ (α : ℝ) * η := by rwa [div_le_iff₀ hη] at hcl
        calc d * ((1 - η ^ 3) / P) ≤ d := mul_le_of_le_one_right hdpos.le hr1
          _ = η ^ (((2 * α : ℕ)) : ℝ) := by rw [hd, Real.rpow_natCast]
          _ ≤ η ^ (4 + 2 * (α : ℝ) * (1 - η)) := by
              apply Real.rpow_le_rpow_of_exponent_ge hη hη1.le
              push_cast; nlinarith
      · simp only [if_neg hk, sub_zero, abs_zero]
        positivity
    · intro k hk1 hk2
      have hk : k = α := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have : η ^ (2 * α) ≤ η ^ (2 * k + 2) :=
            pow_le_pow_of_le_one hη.le hη1.le (by omega)
          linarith
        · have : η ^ (2 * k) < η ^ (2 * α) := pow_lt_pow_right_of_lt_one₀ hη hη1 (by omega)
          linarith
      subst hk
      simp only [if_true]
      rw [abs_of_nonneg (mul_nonneg hdpos.le hr0), mul_div_cancel_left₀ _ hdpos.ne']
      refine ⟨le_rfl, ?_⟩
      have : 1 ≤ (1 + η ^ 3) * P := by nlinarith [pow_pos hη 3]
      linarith
    · simp only [abs_zero, zero_div]
      have : 0 < 1 - ε := by linarith
      positivity
  · intro E _ _ η ε d α T U x y x₀ y₀ hη h14 hηε hε hε1 hd hd2 hdl hdu hT1 hT2 hTU h0 hx hy
    set δ : ℝ := η ^ (2 * α) with hδ
    set P : ℝ := (1 + η ^ 2) ^ α with hPdef
    have hη8 : η ≤ 1 / 8 := by linarith
    have hδpos : 0 < δ := by positivity
    have hPpos : 0 < P := by positivity
    have hdl' : δ * η ^ 2 < d := by rw [hδ, ← pow_add]; exact hdl
    have h64 : η ^ 6 ≤ η ^ 4 := pow_le_pow_of_le_one hη.le (by linarith) (by norm_num)
    have h64' : η ^ 6 * δ ≤ η ^ 4 * δ := mul_le_mul_of_nonneg_right h64 hδpos.le
    have h4 : η ^ 4 * δ ≤ η ^ 2 * d := by
      have e : η ^ 4 * δ = η ^ 2 * (δ * η ^ 2) := by ring
      rw [e]; exact mul_le_mul_of_nonneg_left hdl'.le (by positivity)
    have hw : T (x₀ - y₀) = T (x - y) - T (x - x₀) + T (y - y₀) := by
      simp only [map_sub]; abel
    have hw2 : T (x - y) = T (x - x₀) + T (x₀ - y₀) - T (y - y₀) := by
      simp only [map_sub]; abel
    have hy2 : ‖T (y - y₀)‖ ≤ 2 * (η ^ 4 * δ) := by linarith [hTU (y - y₀)]
    rw [abs_le] at h0
    have hq1 : ‖T (x₀ - y₀)‖ ≤ ‖T (x - y)‖ + ‖T (x - x₀)‖ + ‖T (y - y₀)‖ := by
      rw [hw]
      linarith [norm_add_le (T (x - y) - T (x - x₀)) (T (y - y₀)),
        norm_sub_le (T (x - y)) (T (x - x₀))]
    have hq2 : ‖T (x - y)‖ ≤ ‖T (x - x₀)‖ + ‖T (x₀ - y₀)‖ + ‖T (y - y₀)‖ := by
      rw [hw2]
      linarith [norm_sub_le (T (x - x₀) + T (x₀ - y₀)) (T (y - y₀)),
        norm_add_le (T (x - x₀)) (T (x₀ - y₀))]
    have hwl : d * (1 - 4 * η ^ 2) ≤ ‖T (x - y)‖ := by nlinarith
    have hwu : ‖T (x - y)‖ ≤ d * (1 + 4 * η ^ 2) := by nlinarith
    have h4e : 4 * η ^ 2 ≤ ε := by nlinarith
    constructor
    · -- lower bound
      have hK : d ^ ε * P ≤ 1 := by
        have h1 : d ^ ε ≤ δ ^ ε := Real.rpow_le_rpow hd.le hdu hε.le
        have h2 : δ ^ ε * P = (η ^ (2 * ε) * (1 + η ^ 2)) ^ α := by
          rw [hδ, HV22M376078.powconv hη α ε (2 * ε) rfl, hPdef, mul_pow]
        have h3 : (η ^ (2 * ε) * (1 + η ^ 2)) ^ α ≤ 1 :=
          pow_le_one₀ (by positivity) (HV22M376078.Kc hη hη8 (by linarith))
        nlinarith
      rw [le_div_iff₀ hd]
      have hm : (1 - ε) * (d ^ ε * P) ≤ 1 - 4 * η ^ 2 := by
        have := mul_le_of_le_one_right (by linarith : (0 : ℝ) ≤ 1 - ε) hK
        linarith
      have key : P * ((1 - ε) * d ^ ε * d) ≤ P * ‖x - y‖ := by
        calc P * ((1 - ε) * d ^ ε * d) = ((1 - ε) * (d ^ ε * P)) * d := by ring
          _ ≤ (1 - 4 * η ^ 2) * d := mul_le_mul_of_nonneg_right hm hd.le
          _ ≤ ‖T (x - y)‖ := by linarith
          _ ≤ P * ‖x - y‖ := hT1 _
      exact le_of_mul_le_mul_left key hPpos
    · -- upper bound
      have hdε : 0 < d ^ ε := Real.rpow_pos_of_pos hd ε
      have hK : P * (1 + 4 * η ^ 2) * d ^ ε ≤ 1 := by
        have hsplit : d ^ ε = d ^ (ε / 2) * d ^ (ε / 2) := by
          rw [← Real.rpow_add hd]; ring_nf
        have h1 : d ^ (ε / 2) ≤ (1 / 2) ^ (ε / 2) := Real.rpow_le_rpow hd.le hd2 (by linarith)
        have h1' : d ^ (ε / 2) ≤ δ ^ (ε / 2) := Real.rpow_le_rpow hd.le hdu (by linarith)
        have h2 : δ ^ (ε / 2) * P = (η ^ ε * (1 + η ^ 2)) ^ α := by
          rw [hδ, HV22M376078.powconv hη α (ε / 2) ε (by ring), hPdef, mul_pow]
        have h3 : (η ^ ε * (1 + η ^ 2)) ^ α ≤ 1 :=
          pow_le_one₀ (by positivity) (HV22M376078.Kc hη hη8 (by linarith))
        have h5 := HV22M376078.L2 hη hε hε1 hηε
        have hA : 0 ≤ d ^ (ε / 2) := (Real.rpow_pos_of_pos hd _).le
        have hB : 0 ≤ (1 / 2 : ℝ) ^ (ε / 2) := by positivity
        rw [hsplit]
        calc P * (1 + 4 * η ^ 2) * (d ^ (ε / 2) * d ^ (ε / 2))
            ≤ P * (1 + 4 * η ^ 2) * ((1 / 2) ^ (ε / 2) * δ ^ (ε / 2)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul h1 h1' hA hB
          _ = ((1 / 2) ^ (ε / 2) * (1 + 4 * η ^ 2)) * (δ ^ (ε / 2) * P) := by ring
          _ ≤ 1 * 1 := by
              apply mul_le_mul h5 (by rw [h2]; exact h3) (by positivity) (by norm_num)
          _ = 1 := by ring
      rw [div_le_iff₀ hd, Real.rpow_neg hd.le]
      have hxy : ‖x - y‖ ≤ P * (d * (1 + 4 * η ^ 2)) :=
        le_trans (hT2 _) (mul_le_mul_of_nonneg_left hwu hPpos.le)
      have : P * (d * (1 + 4 * η ^ 2)) ≤ (d ^ ε)⁻¹ * d := by
        rw [inv_mul_eq_div, le_div_iff₀ hdε]
        nlinarith
      linarith
