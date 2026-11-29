import OMAStatements.S_mo_298194
import Mathlib

open OMA.S_mo_298194

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_298194.main := by
  intro L _ _ μ _ J _ hSup hTop hm
  by_contra hcon
  push Not at hcon
  have h1 : ∀ a ∈ J, μ (Set.Ici a)ᶜ = 0 := fun a ha =>
    (prob_compl_eq_zero_iff (hm a ha)).mpr (le_antisymm prob_le_one (hcon a ha))
  have h2 : μ (⋃ a ∈ J, (Set.Ici a)ᶜ) = 0 := (measure_biUnion_null_iff (Set.to_countable J)).mpr h1
  have h3 : ({⊤} : Set L)ᶜ ⊆ ⋃ a ∈ J, (Set.Ici a)ᶜ := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_Ici,
      exists_prop] at hx ⊢
    by_contra hc
    push Not at hc
    apply hx
    have : sSup J ≤ x := sSup_le hc
    rw [hSup] at this
    exact top_le_iff.mp this
  have h4 : μ ({⊤} : Set L)ᶜ = 0 := measure_mono_null h3 h2
  have h5 : μ Set.univ ≤ μ {⊤} + μ ({⊤} : Set L)ᶜ := by
    rw [← Set.union_compl_self ({⊤} : Set L)]
    exact measure_union_le _ _
  rw [hTop, h4, measure_univ] at h5
  norm_num at h5
