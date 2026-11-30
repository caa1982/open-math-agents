import OMAStatements.S_mo_221236
import Mathlib

open OMA.S_mo_221236

theorem OMA.solution : type_of% @OMA.S_mo_221236.main := by
  intro κ _
  by_contra hlt
  push Not at hlt
  obtain ⟨s, hs, hcard⟩ := Order.exists_cof_eq (κ → ℕ)
  rw [← hcard, Cardinal.le_def] at hlt
  obtain ⟨φ⟩ := hlt
  classical
  let f : κ → ℕ := fun a =>
    if h : ∃ g : s, φ g = a then (h.choose : κ → ℕ) a + 1 else 0
  obtain ⟨g, hg, hfg⟩ := hs f
  have hex : ∃ g' : s, φ g' = φ ⟨g, hg⟩ := ⟨⟨g, hg⟩, rfl⟩
  have hch : hex.choose = ⟨g, hg⟩ := φ.injective hex.choose_spec
  have h1 := hfg (φ ⟨g, hg⟩)
  simp only [f, dif_pos hex, hch] at h1
  omega
