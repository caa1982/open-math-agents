import OMAStatements.S_mo_379138
import Mathlib

open OMA.S_mo_379138

theorem lin (L : StrongDual ℝ (ℝ × ℝ)) (a b : ℝ) :
    L (a, b) = a * L (1, 0) + b * L (0, 1) := by
  have : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [this, L.map_add, L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_379138.main := by
  intro f g ε hf hg hε hmax
  set s : Set (ℝ × ℝ) := Set.Iio ε ×ˢ Set.Iio ε with hsdef
  set t : Set (ℝ × ℝ) := {p | ∃ x ∈ Set.Icc (0 : ℝ) 1, f x ≤ p.1 ∧ g x ≤ p.2} with htdef
  have hs1 : Convex ℝ s := (convex_Iio ε).prod (convex_Iio ε)
  have hs2 : IsOpen s := isOpen_Iio.prod isOpen_Iio
  have ht : Convex ℝ t := by
    intro p hp q hq a b ha hb hab
    obtain ⟨x, hx, hx1, hx2⟩ := hp
    obtain ⟨y, hy, hy1, hy2⟩ := hq
    refine ⟨a • x + b • y, convex_Icc 0 1 hx hy ha hb hab, ?_, ?_⟩
    · calc f (a • x + b • y) ≤ a • f x + b • f y := hf.2 hx hy ha hb hab
        _ ≤ (a • p + b • q).1 := by
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          nlinarith
    · calc g (a • x + b • y) ≤ a • g x + b • g y := hg.2 hx hy ha hb hab
        _ ≤ (a • p + b • q).2 := by
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          nlinarith
  have disj : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro p ⟨h1, h2⟩ ⟨x, hx, hx1, hx2⟩
    have := hmax x hx
    simp only [Set.mem_Iio] at h1 h2
    have : max (f x) (g x) < ε := max_lt (by linarith) (by linarith)
    linarith
  obtain ⟨L, u, hsL, htL⟩ := geometric_hahn_banach_open hs1 hs2 ht disj
  have h0 : (0 : ℝ) < u := by
    have := hsL (0, 0) ⟨by simp [hε], by simp [hε]⟩
    rw [lin] at this
    linarith
  set α := L (1, 0) with hαd
  set β := L (0, 1) with hβd
  have hα : 0 ≤ α := by
    by_contra h
    push Not at h
    have hm : ((u + 1) / α, (0 : ℝ)) ∈ s := by
      refine ⟨?_, by simp [hε]⟩
      simp only [Set.mem_Iio]
      have : (u + 1) / α < 0 := div_neg_of_pos_of_neg (by linarith) h
      linarith
    have := hsL _ hm
    rw [lin, ← hαd, ← hβd, div_mul_cancel₀ _ h.ne] at this
    linarith
  have hβ : 0 ≤ β := by
    by_contra h
    push Not at h
    have hm : ((0 : ℝ), (u + 1) / β) ∈ s := by
      refine ⟨by simp [hε], ?_⟩
      simp only [Set.mem_Iio]
      have : (u + 1) / β < 0 := div_neg_of_pos_of_neg (by linarith) h
      linarith
    have := hsL _ hm
    rw [lin, ← hαd, ← hβd, div_mul_cancel₀ _ h.ne] at this
    linarith
  have key : ∀ x ∈ Set.Icc (0 : ℝ) 1, u ≤ f x * α + g x * β := by
    intro x hx
    have := htL (f x, g x) ⟨x, hx, le_rfl, le_rfl⟩
    rwa [lin, ← hαd, ← hβd] at this
  have hab : 0 < α + β := by
    have := key 0 ⟨le_rfl, zero_le_one⟩
    by_contra h
    push Not at h
    have ha0 : α = 0 := by linarith
    have hb0 : β = 0 := by linarith
    rw [ha0, hb0] at this
    linarith
  refine ⟨α / (α + β), ⟨div_nonneg hα hab.le, (div_le_one hab).mpr (by linarith)⟩, fun x hx => ?_⟩
  have := key x hx
  have e : α / (α + β) * f x + (1 - α / (α + β)) * g x = (f x * α + g x * β) / (α + β) := by
    field_simp
    ring
  rw [e]
  exact div_pos (by linarith) hab
