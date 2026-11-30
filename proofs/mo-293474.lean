import OMAStatements.S_mo_293474
import Mathlib

open OMA.S_mo_293474

open Finset

namespace OMA.S_mo_293474

theorem hv_push_sub {G H : Type*} [Fintype G] [Fintype H] [DecidableEq H] (F : G → H)
    (d l : G → ℝ) (h : H) : push F (fun g => d g - l g) h = push F d h - push F l h := by
  unfold push
  rw [Finset.sum_sub_distrib]

theorem hv_card_sum {G H : Type*} [Fintype G] [Fintype H] [DecidableEq H] (F : G → H) :
    (∑ h, ((fiber F h).card : ℝ)) = (Fintype.card G : ℝ) := by
  have := Finset.sum_fiberwise (Finset.univ : Finset G) F (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at this
  exact this

theorem hv_push_empty {G H : Type*} [Fintype G] [Fintype H] [DecidableEq H] (F : G → H)
    (r : G → ℝ) (h : H) (hc : (fiber F h).card = 0) : push F r h = 0 := by
  unfold push
  rw [Finset.card_eq_zero.1 hc, Finset.sum_empty]

theorem hv_part1 {G H : Type*} [Fintype G] [Fintype H] [DecidableEq H] (F : G → H)
    (r : G → ℝ) : ∑ h, |push F r h| ≤ Real.sqrt ((Fintype.card G : ℝ) * energy F r) := by
  have key : (∑ h, |push F r h|) ^ 2 ≤ (∑ h, ((fiber F h).card : ℝ)) * energy F r := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset H)
      (fun h => Real.sqrt ((fiber F h).card : ℝ))
      (fun h => |push F r h| / Real.sqrt ((fiber F h).card : ℝ))
    have e1 : ∀ h, Real.sqrt ((fiber F h).card : ℝ) *
        (|push F r h| / Real.sqrt ((fiber F h).card : ℝ)) = |push F r h| := by
      intro h
      by_cases hc : (fiber F h).card = 0
      · rw [hv_push_empty F r h hc, abs_zero, zero_div, mul_zero]
      · have : 0 < Real.sqrt ((fiber F h).card : ℝ) :=
          Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hc)
        field_simp
    have e2 : ∀ h, Real.sqrt ((fiber F h).card : ℝ) ^ 2 = ((fiber F h).card : ℝ) := fun h =>
      Real.sq_sqrt (Nat.cast_nonneg _)
    have e3 : ∀ h, (|push F r h| / Real.sqrt ((fiber F h).card : ℝ)) ^ 2 =
        (push F r h) ^ 2 / ((fiber F h).card : ℝ) := by
      intro h
      rw [div_pow, sq_abs, e2]
    simp only [e1, e2, e3] at cs
    exact cs
  rw [hv_card_sum] at key
  have := Real.abs_le_sqrt key
  rwa [abs_of_nonneg (Finset.sum_nonneg (fun h _ => abs_nonneg _))] at this

theorem hv_part2 {G H : Type*} [Fintype G] [Fintype H] [DecidableEq H] (F : G → H)
    (r : G → ℝ) : energy F r ≤ ∑ g, r g ^ 2 := by
  unfold energy
  rw [← Finset.sum_fiberwise (Finset.univ : Finset G) F (fun g => r g ^ 2)]
  apply Finset.sum_le_sum
  intro h _
  by_cases hc : (fiber F h).card = 0
  · rw [hv_push_empty F r h hc]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    exact Finset.sum_nonneg (fun g _ => sq_nonneg _)
  · have hpos : (0 : ℝ) < ((fiber F h).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc
    rw [div_le_iff₀ hpos]
    have := sq_sum_le_card_mul_sum_sq (s := fiber F h) (f := r)
    unfold push
    unfold fiber at this ⊢
    linarith [this]

theorem hv_part3 {G H I : Type*} [Fintype G] [Fintype H] [DecidableEq H] [Fintype I]
    (F : G → H) (r : G → ℝ) (a : I → ℝ) (φ : I → G → ℝ) (hr : ∀ g, r g = ∑ i, a i * φ i g) :
    energy F r = ∑ i, ∑ j, a i * a j * gram F φ i j := by
  have hp : ∀ h, push F r h = ∑ i, a i * push F (φ i) h := by
    intro h
    unfold push
    simp only [hr, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hh : ∀ h, (push F r h) ^ 2 / ((fiber F h).card : ℝ) =
      ∑ i, ∑ j, a i * a j * (push F (φ i) h * push F (φ j) h / ((fiber F h).card : ℝ)) := by
    intro h
    rw [hp, sq, Finset.sum_mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold energy gram
  simp only [hh]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]

end OMA.S_mo_293474

theorem OMA.solution : type_of% @OMA.S_mo_293474.main := by
  intro G H _ _ _ _ _ Q F c k _ _ _ _ l d r
  refine ⟨?_, OMA.S_mo_293474.hv_part2 F r, fun I _ a φ hr => OMA.S_mo_293474.hv_part3 F r a φ hr⟩
  have hd : ∀ h, push F d h = push F l h + push F r h := by
    intro h
    have := OMA.S_mo_293474.hv_push_sub F d l h
    show push F d h = push F l h + push F (fun g => d g - l g) h
    rw [this]; ring
  unfold observed
  calc ∑ h, |push F d h| ≤ ∑ h, (|push F l h| + |push F r h|) := by
        apply Finset.sum_le_sum
        intro h _
        rw [hd]
        exact abs_add_le _ _
    _ = ∑ h, |push F l h| + ∑ h, |push F r h| := Finset.sum_add_distrib
    _ ≤ _ := by
        have := OMA.S_mo_293474.hv_part1 F r
        linarith
