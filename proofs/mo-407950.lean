import OMAStatements.S_mo_407950
import Mathlib

open OMA.S_mo_407950

theorem OMA.solution : type_of% @OMA.S_mo_407950.main := by
  intro M f h
  classical
  set p : (Fin 4 → Bool) → Prop := fun σ => ∀ m : Fin M, ∃ i : Fin 3, σ (f m i).1 = (f m i).2
    with hp
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ) p
  have hcard : (Finset.univ : Finset (Fin 4 → Bool)).card = 16 := by simp
  rw [h, hcard] at htot
  have h1 : (Finset.univ.filter (fun σ => ¬ p σ)).card = 1 := by omega
  obtain ⟨σ0, hσ0⟩ := Finset.card_eq_one.mp h1
  have hn0 : ¬ p σ0 := by
    have : σ0 ∈ Finset.univ.filter (fun σ => ¬ p σ) := by rw [hσ0]; simp
    simpa using this
  simp only [hp, not_forall, not_exists] at hn0
  obtain ⟨m, hm⟩ := hn0
  have hlt : (Finset.univ.image (fun i : Fin 3 => (f m i).1)).card <
      (Finset.univ : Finset (Fin 4)).card := by
    calc _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
      _ < _ := by simp
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let σ1 := Function.update σ0 w (!σ0 w)
  have hne : σ1 ≠ σ0 := by
    intro he
    have := congrFun he w
    simp [σ1] at this
  have hn1 : ¬ p σ1 := by
    simp only [hp, not_forall, not_exists]
    refine ⟨m, fun i => ?_⟩
    have hiw : (f m i).1 ≠ w := by
      intro hh
      exact hw (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hh⟩)
    simp only [σ1, Function.update_of_ne hiw]
    exact hm i
  have hmem : σ1 ∈ Finset.univ.filter (fun σ => ¬ p σ) := by simp [hn1]
  rw [hσ0, Finset.mem_singleton] at hmem
  exact hne hmem
