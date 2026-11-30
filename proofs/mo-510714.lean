import OMAStatements.S_mo_510714
import Mathlib

open OMA.S_mo_510714
open CategoryTheory

theorem memInfHV {α ι : Type*} [Fintype α] [DecidableEq α] (s : Finset ι) (f : ι → Finset α)
    (a : α) : a ∈ s.inf f ↔ ∀ i ∈ s, a ∈ f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => simp [Finset.inf_cons, ih]

theorem OMA.solution : type_of% @OMA.S_mo_510714.main := by
  intro C _ _ _ _ _ G
  constructor
  · rw [isSeparator_def, generators, memInfHV]
    constructor
    · intro h X Y f g hfg
      by_contra hne
      have h1 := h ⟨X, Y, f, g⟩ (by simp [distinctPairs, hne])
      simp only [witnessSources, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1
      obtain ⟨⟨A, k⟩, hk, rfl⟩ := h1
      exact hk (hfg k)
    · intro h p hp
      obtain ⟨X, Y, f, g⟩ := p
      simp only [distinctPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [witnessSources, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      by_contra hc
      apply hp
      apply h f g
      intro k
      by_contra hk
      exact hc ⟨⟨G, k⟩, hk, rfl⟩
  · rw [isCoseparator_def, cogenerators, memInfHV]
    constructor
    · intro h X Y f g hfg
      by_contra hne
      have h1 := h ⟨X, Y, f, g⟩ (by simp [distinctPairs, hne])
      simp only [witnessTargets, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1
      obtain ⟨⟨A, k⟩, hk, rfl⟩ := h1
      exact hk (hfg k)
    · intro h p hp
      obtain ⟨X, Y, f, g⟩ := p
      simp only [distinctPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [witnessTargets, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      by_contra hc
      apply hp
      apply h f g
      intro k
      by_contra hk
      exact hc ⟨⟨G, k⟩, hk, rfl⟩
