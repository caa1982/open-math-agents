import OMAStatements.S_mo_199444
import Mathlib

open OMA.S_mo_199444
open Set

theorem OMA.solution : type_of% @OMA.S_mo_199444.main := by
  rintro ⟨f, hf0, _, _, hconv, hg0, _, hgrow⟩
  have hq : ∀ x l : ℝ, 0 ≤ x → 0 ≤ l → (x, l) ∈ quadrant := fun x l hx hl =>
    Set.mem_prod.mpr ⟨hx, hl⟩
  have hbdd : ∀ l : ℝ, 0 ≤ l → BddBelow ((fun x : ℝ => f (x, l)) '' Ici 0) := by
    intro l hl
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hf0 _ (hq x l hx hl)
  have hne : ∀ l : ℝ, ((fun x : ℝ => f (x, l)) '' Ici 0).Nonempty := fun l =>
    ⟨f (0, l), 0, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hle : ∀ x0 : ℝ, 0 ≤ x0 → ∀ x : ℝ, 0 ≤ x → 2 * g f 1 ≤ f (x, 2) + f (x0, 0) := by
    intro x0 hx0 x hx
    have hc := hconv.2 (hq x 2 hx (by norm_num)) (hq x0 0 hx0 le_rfl)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hp : (1 / 2 : ℝ) • ((x, 2) : ℝ × ℝ) + (1 / 2 : ℝ) • (x0, 0) = (x / 2 + x0 / 2, 1) := by
      ext <;> simp <;> ring
    rw [hp, smul_eq_mul, smul_eq_mul] at hc
    have hg1 : g f 1 ≤ f (x / 2 + x0 / 2, 1) :=
      csInf_le (hbdd 1 (by norm_num)) ⟨x / 2 + x0 / 2, by simp only [mem_Ici]; positivity, rfl⟩
    linarith
  have h2 : ∀ x0 : ℝ, 0 ≤ x0 → 2 * g f 1 - f (x0, 0) ≤ g f 2 := by
    intro x0 hx0
    apply le_csInf (hne 2)
    rintro _ ⟨x, hx, rfl⟩
    linarith [hle x0 hx0 x hx]
  have h3 : 2 * g f 1 - g f 2 ≤ g f 0 := by
    apply le_csInf (hne 0)
    rintro _ ⟨x0, hx0, rfl⟩
    linarith [h2 x0 hx0]
  have h4 := hgrow 1 (by norm_num) 2 (by norm_num)
  rw [mul_one] at h4
  linarith
