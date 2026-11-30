import OMAStatements.S_mo_76711
import Mathlib

open OMA.S_mo_76711
open scoped BigOperators

theorem hv_csum {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (q : X → Y) (w : X → X → ℝ) (g : Y → Y → ℝ) :
    ∑ a, ∑ b, contraction q w a b * g a b = ∑ x, ∑ y, w x y * g (q x) (q y) := by
  simp only [contraction, Finset.sum_mul, ite_mul, zero_mul]
  calc _ = ∑ a, ∑ x, ∑ b, (if q x = a then
        ∑ y, (if q y = b then w x y * g a b else 0) else 0) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ x, ∑ a, ∑ b, (if q x = a then
        ∑ y, (if q y = b then w x y * g a b else 0) else 0) := Finset.sum_comm
    _ = ∑ x, ∑ b, ∑ y, (if q y = b then w x y * g (q x) b else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
          Finset.mem_univ, if_true]
    _ = ∑ x, ∑ y, ∑ b, (if q y = b then w x y * g (q x) b else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := by simp

theorem OMA.solution : type_of% @OMA.S_mo_76711.main := by
  intro X Y _ _ _ q w hw hsym hdeg hab
  have hdegc : ∀ a, degree (contraction q w) a = ∑ b, contraction q w a b * 1 := by
    intro a; simp [degree]
  have hpart : ∀ f : Y → ℝ,
      energy (contraction q w) f = energy w (f ∘ q) ∧
      mass (contraction q w) f = mass w (f ∘ q) ∧
      meanNumerator (contraction q w) f = meanNumerator w (f ∘ q) := by
    intro f
    refine ⟨?_, ?_, ?_⟩
    · unfold energy
      rw [hv_csum q w (fun a b => (f a - f b) ^ 2 / 2)]
      rfl
    · unfold mass degree
      have := hv_csum q w (fun a _ => f a ^ 2)
      simp only [Finset.sum_mul] at this ⊢
      rw [this]
      rfl
    · unfold meanNumerator degree
      have := hv_csum q w (fun a _ => f a)
      simp only [Finset.sum_mul] at this ⊢
      rw [this]
      rfl
  refine ⟨hpart, ?_⟩
  obtain ⟨a, b, hab⟩ := hab
  have hsub : quotientValues (contraction q w) ⊆ quotientValues w := by
    rintro r ⟨f, h1, h2, rfl⟩
    obtain ⟨e1, e2, e3⟩ := hpart f
    exact ⟨f ∘ q, e3 ▸ h1, e2 ▸ h2, by rw [e1, e2]⟩
  have hbdd : BddBelow (quotientValues w) := by
    refine ⟨0, ?_⟩
    rintro r ⟨f, -, h2, rfl⟩
    apply div_nonneg _ h2.le
    unfold energy
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (hw x y) (by positivity)
  have hne : (quotientValues (contraction q w)).Nonempty := by
    set C := contraction q w
    have da := hdeg a
    have db := hdeg b
    let f : Y → ℝ := fun y => (if y = a then 1 / degree C a else 0) -
      (if y = b then 1 / degree C b else 0)
    refine ⟨_, f, ?_, ?_, rfl⟩
    · unfold meanNumerator
      simp only [f, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      field_simp
      ring
    · unfold mass
      have hfa : f a = 1 / degree C a := by simp [f, hab]
      have hle : degree C a * f a ^ 2 ≤ ∑ y, degree C y * f y ^ 2 :=
        Finset.single_le_sum (f := fun y => degree C y * f y ^ 2)
          (fun y _ => mul_nonneg (hdeg y).le (sq_nonneg _)) (Finset.mem_univ a)
      have hpos : 0 < degree C a * f a ^ 2 := by
        rw [hfa]; positivity
      linarith
  exact csInf_le_csInf hbdd hne hsub
