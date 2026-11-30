import OMAStatements.S_mo_282245
import Mathlib

open OMA.S_mo_282245

theorem OMA.solution : type_of% @OMA.S_mo_282245.main := by
  intro g Λ b r _ E R _ _ _ _ d pos _ hL hR
  constructor
  · intro hE i
    obtain ⟨x, hx⟩ := hE.2 (b.coord (Sum.inl i))
    have h1 := hL x i
    rw [hx] at h1
    simp at h1
    have h2 : d i * (-(b.repr x (Sum.inr i))) = 1 := by linarith
    exact Int.eq_one_of_mul_eq_one_right (pos i).le h2
  · intro hd
    have hL' : ∀ x i, E x (b (Sum.inl i)) = -(b.equivFun x (Sum.inr i)) := fun x i => by
      simp [hL, hd]
    have hR' : ∀ x i, E x (b (Sum.inr i)) = b.equivFun x (Sum.inl i) := fun x i => by
      simp [hR, hd]
    constructor
    · intro x y hxy
      apply b.equivFun.injective
      funext j
      cases j with
      | inl i =>
        have h1 := hR' x i
        have h2 := hR' y i
        rw [hxy] at h1
        linarith
      | inr i =>
        have h1 := hL' x i
        have h2 := hL' y i
        rw [hxy] at h1
        linarith
    · intro φ
      refine ⟨b.equivFun.symm (Sum.elim (fun i => φ (b (Sum.inr i))) (fun i => -φ (b (Sum.inl i)))), ?_⟩
      apply b.ext
      intro j
      cases j with
      | inl i => simp [hL']
      | inr i => simp [hR']
