import OMAStatements.S_mo_357708
import Mathlib

open OMA.S_mo_357708

/-- Counterexample: A = B = ℝ with the product form; the associative inner product
x.1 y.1 + 2 x.2 y.2 on ℝ × ℝ is not a positive multiple of the sum of the factor forms,
so the Euclidean structure on a product of simple algebras is not unique (independent
scalings on the two factors). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357708.main) := by
  intro h
  let bR : LinearMap.BilinForm ℝ ℝ := LinearMap.mul ℝ ℝ
  have hbR : ∀ x y : ℝ, bR x y = x * y := fun x y => rfl
  have hR : IsAssocInner (fun x y : ℝ => x * y) bR :=
    ⟨fun x y => by rw [hbR, hbR, mul_comm], fun x hx => by rw [hbR]; exact mul_self_pos.2 hx,
      fun x y z => by rw [hbR, hbR]; ring⟩
  have hS : IsSimpleAlg ℝ := ⟨inferInstance, fun I _ => Ideal.eq_bot_or_top I⟩
  let b : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
    bR.compl₁₂ (LinearMap.fst ℝ ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ) +
      (2 : ℝ) • bR.compl₁₂ (LinearMap.snd ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ)
  have hb' : ∀ x y : ℝ × ℝ, b x y = x.1 * y.1 + 2 * (x.2 * y.2) := fun x y => rfl
  have hb : IsAssocInner (fun x y : ℝ × ℝ => (x.1 * y.1, x.2 * y.2)) b := by
    refine ⟨fun x y => by rw [hb', hb']; ring, fun x hx => ?_, fun x y z => by rw [hb', hb']; ring⟩
    rw [hb']
    rcases x with ⟨x1, x2⟩
    by_cases h1 : x1 = 0
    · have h2 : x2 ≠ 0 := fun h2 => hx (by simp [h1, h2])
      have := mul_self_pos.2 h2
      simp only
      nlinarith [mul_self_nonneg x1]
    · have := mul_self_pos.2 h1
      simp only
      nlinarith [mul_self_nonneg x2]
  obtain ⟨c, hc, hcb⟩ := h ℝ ℝ bR bR hS hS hR hR b hb
  have e1 := hcb (1, 0) (1, 0)
  have e2 := hcb (0, 1) (0, 1)
  rw [hb', hbR, hbR] at e1 e2
  norm_num at e1 e2
  linarith
