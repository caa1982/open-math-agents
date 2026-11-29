import OMAStatements.S_mo_449959
import Mathlib

open OMA.S_mo_449959

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449959.main) := by
  intro h
  set x : Fin 2 →₀ ℕ := Finsupp.single 0 1 with hx
  set y : Fin 2 →₀ ℕ := Finsupp.single 1 1 with hy
  set f : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.monomial (x + x) 1 + MvPolynomial.monomial (x + y) 1 +
      MvPolynomial.monomial (y + y) 1 with hf
  have hxx_xy : x + x ≠ x + y := by
    intro e; have := congrArg (fun g => g 1) e; simp [hx, hy] at this
  have hyy_xy : y + y ≠ x + y := by
    intro e; have := congrArg (fun g => g 0) e; simp [hx, hy] at this
  have hxx_yy : x + x ≠ y + y := by
    intro e; have := congrArg (fun g => g 0) e; simp [hx, hy] at this
  have hc : ∀ g, MvPolynomial.coeff g f =
      (if x + x = g then 1 else 0) + (if x + y = g then 1 else 0) + (if y + y = g then 1 else 0) := by
    intro g
    simp only [hf, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial]
  have mxy : x + y ∈ f.support := by
    rw [MvPolynomial.mem_support_iff, hc]
    simp [hxx_xy, hyy_xy]
  have mxx : x + x ∈ f.support := by
    rw [MvPolynomial.mem_support_iff, hc]
    simp [hxx_xy.symm, hxx_yy.symm]
  have myy : y + y ∈ f.support := by
    rw [MvPolynomial.mem_support_iff, hc]
    simp [hxx_yy, hyy_xy.symm]
  have hsupp : ∀ b ∈ f.support, b = x + x ∨ b = x + y ∨ b = y + y := by
    intro b hb
    rw [MvPolynomial.mem_support_iff, hc] at hb
    by_cases h1 : x + x = b
    · exact Or.inl h1.symm
    by_cases h2 : x + y = b
    · exact Or.inr (Or.inl h2.symm)
    by_cases h3 : y + y = b
    · exact Or.inr (Or.inr h3.symm)
    simp [h1, h2, h3] at hb
  have hmax : ∀ b ∈ f.support, x + y ≤ b → b = x + y := by
    intro b hb hle
    rcases hsupp b hb with rfl | rfl | rfl
    · exfalso
      have := hle 1
      simp [hx, hy] at this
    · rfl
    · exfalso
      have := hle 0
      simp [hx, hy] at this
  obtain ⟨m, hm⟩ := h ℚ 2 f (x + y) mxy hmax
  have l1 := m.le_degree mxx
  have l2 := m.le_degree myy
  rw [hm] at l1 l2
  simp only [map_add] at l1 l2
  rcases le_total (m.toSyn x) (m.toSyn y) with hle | hle
  · have h3 : m.toSyn x + m.toSyn y ≤ m.toSyn y + m.toSyn y := add_le_add_left hle (m.toSyn y)
    have heq : m.toSyn (y + y) = m.toSyn (x + y) := by
      simp only [map_add]; exact le_antisymm l2 h3
    exact hyy_xy (m.toSyn.injective heq)
  · have h3 : m.toSyn x + m.toSyn y ≤ m.toSyn x + m.toSyn x := add_le_add_right hle (m.toSyn x)
    have heq : m.toSyn (x + x) = m.toSyn (x + y) := by
      simp only [map_add]; exact le_antisymm l1 h3
    exact hxx_xy (m.toSyn.injective heq)
