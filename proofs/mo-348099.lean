import OMAStatements.S_mo_348099
import Mathlib

open OMA.S_mo_348099
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_348099.main := by
  intro C _ A₁ A₂ B₁ B₂ e₁ e₂ f r₁ s₁ r₂ s₂ hc h1 h2 h3 h4
  have hs1 : s₁ ≫ e₁ = s₁ := by rw [← h1, ← Category.assoc, h2, Category.id_comp]
  have hr2 : e₂ ≫ r₂ = r₂ := by rw [← h3, Category.assoc, h4, Category.comp_id]
  have hfr : f ≫ r₂ = r₁ ≫ s₁ ≫ f ≫ r₂ := by
    calc f ≫ r₂ = (f ≫ e₂) ≫ r₂ := by rw [Category.assoc, hr2]
      _ = (r₁ ≫ s₁) ≫ f ≫ r₂ := by rw [← hc, h1, Category.assoc]
      _ = r₁ ≫ s₁ ≫ f ≫ r₂ := by simp only [Category.assoc]
  have hsf : s₁ ≫ f = s₁ ≫ f ≫ r₂ ≫ s₂ := by
    calc s₁ ≫ f = (s₁ ≫ e₁) ≫ f := by rw [hs1]
      _ = s₁ ≫ f ≫ r₂ ≫ s₂ := by rw [Category.assoc, hc, h3]
  constructor
  · intro hiso
    obtain ⟨h, hh1, hh2⟩ := hiso.out
    refine ⟨r₂ ≫ h ≫ s₁, ?_, ?_⟩
    · calc f ≫ r₂ ≫ h ≫ s₁ = (f ≫ r₂) ≫ h ≫ s₁ := by simp only [Category.assoc]
        _ = (r₁ ≫ s₁ ≫ f ≫ r₂) ≫ h ≫ s₁ := by rw [← hfr]
        _ = r₁ ≫ ((s₁ ≫ f ≫ r₂) ≫ h) ≫ s₁ := by simp only [Category.assoc]
        _ = e₁ := by rw [hh1, Category.id_comp, h1]
    · calc (r₂ ≫ h ≫ s₁) ≫ f = r₂ ≫ h ≫ (s₁ ≫ f) := by simp only [Category.assoc]
        _ = r₂ ≫ h ≫ (s₁ ≫ f ≫ r₂ ≫ s₂) := by rw [← hsf]
        _ = r₂ ≫ (h ≫ (s₁ ≫ f ≫ r₂)) ≫ s₂ := by simp only [Category.assoc]
        _ = e₂ := by rw [hh2, Category.id_comp, h3]
  · rintro ⟨g, hfg, hgf⟩
    refine ⟨⟨s₂ ≫ g ≫ r₁, ?_, ?_⟩⟩
    · calc (s₁ ≫ f ≫ r₂) ≫ s₂ ≫ g ≫ r₁ = s₁ ≫ (f ≫ (r₂ ≫ s₂)) ≫ g ≫ r₁ := by
            simp only [Category.assoc]
        _ = s₁ ≫ (e₁ ≫ f) ≫ g ≫ r₁ := by rw [h3, hc]
        _ = (s₁ ≫ e₁) ≫ (f ≫ g) ≫ r₁ := by simp only [Category.assoc]
        _ = (s₁ ≫ e₁) ≫ e₁ ≫ r₁ := by rw [hfg]
        _ = 𝟙 B₁ := by rw [hs1, ← Category.assoc, hs1, h2]
    · calc (s₂ ≫ g ≫ r₁) ≫ s₁ ≫ f ≫ r₂ = s₂ ≫ g ≫ (r₁ ≫ s₁) ≫ f ≫ r₂ := by
            simp only [Category.assoc]
        _ = s₂ ≫ g ≫ (f ≫ e₂) ≫ r₂ := by rw [h1, ← Category.assoc e₁ f, hc]
        _ = s₂ ≫ (g ≫ f) ≫ (e₂ ≫ r₂) := by simp only [Category.assoc]
        _ = s₂ ≫ r₂ := by rw [hgf, hr2, hr2]
        _ = 𝟙 B₂ := h4
