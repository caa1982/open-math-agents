import OMAStatements.S_mo_215798
import Mathlib

open OMA.S_mo_215798

open Filter Asymptotics

namespace OMA.S_mo_215798

universe u

theorem hv_p1 : ∀ (f : ℝ → ℝ) (s : ℝ), ContinuousOn f (Set.Ioi s) →
    ∃ (g : FunctionRep) (n : ℕ), ∀ x : ℝ, (n : ℝ) ≤ x → g x = f x := by
  intro f s hf
  obtain ⟨n, hn⟩ := exists_nat_gt s
  refine ⟨⟨fun x => f (max x n), ?_⟩, n, fun x hx => ?_⟩
  · exact hf.comp_continuous (continuous_id.max continuous_const)
      (fun x => lt_of_lt_of_le hn (le_max_right _ _))
  · show f (max x n) = f x
    rw [max_eq_left hx]

theorem hv_le_iff (i : Option ℕ) (f g : FunctionRep) :
    ofFunction i f ≤ ofFunction i g ↔ (f : ℝ → ℝ) =O[tailFilter i] (g : ℝ → ℝ) := by
  unfold ofFunction
  rw [toAntisymmetrization_le_toAntisymmetrization_iff]
  rfl

theorem hv_p2 (f g : FunctionRep) : ofFunction none f ≤ ofFunction none g ↔ finiteLimits f g := by
  rw [hv_le_iff]
  show (f : ℝ → ℝ) =O[atTop] (g : ℝ → ℝ) ↔ _
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h.bound
    have hev : ∀ᶠ x in atTop, ratio (f x) (g x) ≤ ((|c| : ℝ) : EReal) ∧
        ((-|c| : ℝ) : EReal) ≤ ratio (f x) (g x) := by
      filter_upwards [hc] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hx
      unfold ratio
      by_cases hg : g x = 0
      · have h0 : f x = 0 := by
          rw [hg, abs_zero, mul_zero] at hx; exact abs_nonpos_iff.1 hx
        rw [if_neg (by tauto), h0, hg, div_zero]
        constructor
        · exact_mod_cast abs_nonneg c
        · exact_mod_cast neg_nonpos.2 (abs_nonneg c)
      · rw [if_neg (by tauto)]
        have h1 : |f x / g x| ≤ |c| := by
          rw [abs_div, div_le_iff₀ (abs_pos.2 hg)]
          exact hx.trans (mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg _))
        have h2 := abs_le.1 h1
        exact ⟨EReal.coe_le_coe_iff.2 h2.2, EReal.coe_le_coe_iff.2 h2.1⟩
    constructor
    · calc (⊥ : EReal) < ((-|c| : ℝ) : EReal) := EReal.bot_lt_coe _
        _ ≤ _ := le_liminf_of_le (by isBoundedDefault) (hev.mono fun x hx => hx.2)
    · calc _ ≤ ((|c| : ℝ) : EReal) := limsup_le_of_le (by isBoundedDefault) (hev.mono fun x hx => hx.1)
        _ < ⊤ := EReal.coe_lt_top _
  · rintro ⟨h1, h2⟩
    obtain ⟨a, -, ha⟩ := EReal.lt_iff_exists_real_btwn.1 h1
    obtain ⟨b, hb, -⟩ := EReal.lt_iff_exists_real_btwn.1 h2
    have e1 := eventually_lt_of_lt_liminf ha
    have e2 := eventually_lt_of_limsup_lt hb
    refine IsBigO.of_bound (max |a| |b|) ?_
    filter_upwards [e1, e2] with x hx1 hx2
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    unfold ratio at hx1 hx2
    by_cases hg : g x = 0
    · by_cases hf : f x = 0
      · rw [hf, abs_zero]; positivity
      · rw [if_pos ⟨hg, hf⟩] at hx2; exact absurd hx2 (not_lt.2 le_top)
    · rw [if_neg (by tauto)] at hx1 hx2
      have q1 : a < f x / g x := EReal.coe_lt_coe_iff.1 hx1
      have q2 : f x / g x < b := EReal.coe_lt_coe_iff.1 hx2
      have q3 : |f x / g x| ≤ max |a| |b| := by
        rw [abs_le]; constructor
        · have := neg_abs_le a
          have := le_max_left |a| |b|
          linarith
        · have := le_abs_self b
          have := le_max_right |a| |b|
          linarith
      rw [abs_div, div_le_iff₀ (abs_pos.2 hg)] at q3
      exact q3

theorem hv_pts (N : ℝ) : ∃ x : ℝ, N ≤ x ∧ Real.sin x = 1 := by
  obtain ⟨k, hk⟩ := exists_nat_gt N
  refine ⟨Real.pi / 2 + k * (2 * Real.pi), ?_, ?_⟩
  · have := Real.pi_gt_three
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  · rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]

theorem hv_pts' (N : ℝ) : ∃ x : ℝ, N ≤ x ∧ Real.sin x = -1 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max N 0)
  refine ⟨-(Real.pi / 2) + (k + 1 : ℕ) * (2 * Real.pi), ?_, ?_⟩
  · have := Real.pi_gt_three
    have h1 := le_max_left N 0
    have h2 := le_max_right N 0
    push_cast
    nlinarith
  · rw [Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]

theorem hv_p3 : ∃ f g : FunctionRep, (∀ x, 0 < f x ∧ 0 < g x) ∧
    ¬ ofFunction none f ≤ ofFunction none g ∧ ¬ ofFunction none g ≤ ofFunction none f := by
  refine ⟨⟨fun _ => 1, continuous_const⟩,
    ⟨fun x => Real.exp (x * Real.sin x), by fun_prop⟩, fun x => ⟨one_pos, Real.exp_pos _⟩, ?_, ?_⟩
  · rw [hv_le_iff]
    intro h
    obtain ⟨c, hc⟩ := h.bound
    obtain ⟨N, hN⟩ := eventually_atTop.1 hc
    obtain ⟨x, hx, hs⟩ := hv_pts' (max N (|c| + 1))
    have h1 := hN x ((le_max_left _ _).trans hx)
    have h2 : |c| + 1 ≤ x := (le_max_right _ _).trans hx
    simp only [ContinuousMap.coe_mk, hs, mul_neg, mul_one, norm_one, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at h1
    have h3 := Real.add_one_le_exp x
    have h4 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h5 := Real.exp_pos (-x)
    have h6 : c ≤ |c| := le_abs_self c
    nlinarith
  · rw [hv_le_iff]
    intro h
    obtain ⟨c, hc⟩ := h.bound
    obtain ⟨N, hN⟩ := eventually_atTop.1 hc
    obtain ⟨x, hx, hs⟩ := hv_pts (max N (|c| + 1))
    have h1 := hN x ((le_max_left _ _).trans hx)
    have h2 : |c| + 1 ≤ x := (le_max_right _ _).trans hx
    simp only [ContinuousMap.coe_mk, hs, mul_one, norm_one, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at h1
    have h3 := Real.add_one_le_exp x
    have h6 : c ≤ |c| := le_abs_self c
    linarith

theorem hv_p4 (n m : ℕ) (h : n ≤ m) (x : Stage (some n)) :
    inclusion m (transition n m h x) = inclusion n x := by
  induction x using Quotient.inductionOn
  rfl

theorem hv_tail (f g : FunctionRep) (h : (f : ℝ → ℝ) =O[atTop] (g : ℝ → ℝ)) :
    ∃ m : ℕ, (f : ℝ → ℝ) =O[tailFilter (some m)] (g : ℝ → ℝ) := by
  obtain ⟨c, hc⟩ := h.bound
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  refine ⟨⌈N⌉₊, IsBigO.of_bound c ?_⟩
  show ∀ᶠ x in 𝓟 (Set.Ici ((⌈N⌉₊ : ℕ) : ℝ)), _
  rw [eventually_principal]
  intro x hx
  exact hN x ((Nat.le_ceil N).trans hx)

theorem hv_p5 : ∀ (P : Type u) [PartialOrder P] (F : ∀ n : ℕ, Stage (some n) →o P),
    (∀ (n m : ℕ) (h : n ≤ m) (x : Stage (some n)), F m (transition n m h x) = F n x) →
    ∃! v : Stage none →o P, ∀ (n : ℕ) (x : Stage (some n)), v (inclusion n x) = F n x := by
  intro P _ F hF
  let v' : Representative none → P := fun f => F 0 (ofFunction (some 0) f.val)
  have hmono : ∀ f g : Representative none, f ≤ g → v' f ≤ v' g := by
    intro f g hfg
    obtain ⟨m, hm⟩ := hv_tail f.val g.val hfg
    have e1 := hF 0 m (Nat.zero_le m) (ofFunction (some 0) f.val)
    have e2 := hF 0 m (Nat.zero_le m) (ofFunction (some 0) g.val)
    show F 0 (ofFunction (some 0) f.val) ≤ F 0 (ofFunction (some 0) g.val)
    rw [← e1, ← e2]
    apply (F m).monotone
    show ofFunction (some m) f.val ≤ ofFunction (some m) g.val
    rw [hv_le_iff]; exact hm
  let v0 : Stage none → P := Quotient.lift v' (fun a b hab => le_antisymm (hmono a b hab.1) (hmono b a hab.2))
  have hv0mono : Monotone v0 := by
    intro x y hxy
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact hmono _ _ hxy
  refine ⟨⟨v0, hv0mono⟩, ?_, ?_⟩
  · intro n x
    induction x using Quotient.inductionOn with
    | h f =>
      have e := hF 0 n (Nat.zero_le n) (ofFunction (some 0) f.val)
      exact e.symm
  · intro w hw
    ext y
    induction y using Quotient.inductionOn with
    | h f =>
      have e := hw 0 (ofFunction (some 0) f.val)
      exact e
end OMA.S_mo_215798

theorem OMA.solution : type_of% @OMA.S_mo_215798.main := by
  exact ⟨OMA.S_mo_215798.hv_p1, OMA.S_mo_215798.hv_p2, OMA.S_mo_215798.hv_p3,
    OMA.S_mo_215798.hv_p4, OMA.S_mo_215798.hv_p5⟩
