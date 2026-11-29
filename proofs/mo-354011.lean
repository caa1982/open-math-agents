import OMAStatements.S_mo_354011
import Mathlib

open OMA.S_mo_354011

theorem OMA.solution : type_of% @OMA.S_mo_354011.main := by
  intro α _ F X hU
  set R := representatives F X with hRdef
  have memR : ∀ S, S ∈ R ↔ S ∈ F ∧ ∀ T ∈ F, T \ X = S \ X → T ⊆ S := by
    intro S
    rw [hRdef, representatives]
    simp
  have hRF : R ⊆ F := fun S hS => ((memR S).1 hS).1
  have hsc : SupClosed (F : Set (Finset α)) := by
    intro A hA B hB
    exact hU A hA B hB
  have hmax : ∀ S ∈ F, ∃ M ∈ R, M \ X = S \ X := by
    intro S hS
    set G := F.filter (fun T => T \ X = S \ X) with hG
    have hSG : S ∈ G := by simp [hG, hS]
    have hMF : G.sup id ∈ F := hsc.finsetSup_mem ⟨S, hSG⟩ (fun T hT => (Finset.mem_filter.1 hT).1)
    have hle : ∀ T ∈ G, T ⊆ G.sup id := fun T hT => Finset.le_sup (f := id) hT
    have hMX : G.sup id \ X = S \ X := by
      apply Finset.Subset.antisymm
      · intro y hy
        rw [Finset.mem_sdiff] at hy
        obtain ⟨T, hT, hyT⟩ := Finset.mem_sup.1 hy.1
        have hT' := (Finset.mem_filter.1 hT).2
        have : y ∈ T \ X := Finset.mem_sdiff.2 ⟨hyT, hy.2⟩
        rwa [hT'] at this
      · exact Finset.sdiff_subset_sdiff (hle S hSG) (le_refl X)
    refine ⟨G.sup id, (memR _).2 ⟨hMF, fun T hT hTX => ?_⟩, hMX⟩
    apply hle
    simp only [hG, Finset.mem_filter]
    exact ⟨hT, hTX.trans hMX⟩
  have hinj : Set.InjOn (fun S : Finset α => S \ X) (R : Set (Finset α)) := by
    intro S hS S' hS' h
    have h1 := ((memR S).1 hS).2 S' ((memR S').1 hS').1 h.symm
    have h2 := ((memR S').1 hS').2 S ((memR S).1 hS).1 h
    exact Finset.Subset.antisymm h2 h1
  have hproj : project F X = R.image (fun S => S \ X) := by
    ext A
    simp only [project, Finset.mem_image]
    constructor
    · rintro ⟨S, hS, rfl⟩
      obtain ⟨M, hM, hMX⟩ := hmax S hS
      exact ⟨M, hM, hMX⟩
    · rintro ⟨S, hS, rfl⟩
      exact ⟨S, hRF hS, rfl⟩
  have hcardR : (project F X).card = R.card := by
    rw [hproj, Finset.card_image_of_injOn hinj]
  have hRle : R.card ≤ F.card := Finset.card_le_card hRF
  refine ⟨?_, ?_⟩
  · rw [hcardR, Finset.card_sdiff_of_subset hRF]
    omega
  · intro x hx
    have h1 : containing (project F X) x = (containing R x).image (fun S => S \ X) := by
      ext A
      simp only [containing, hproj, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨S, hS, rfl⟩, hxA⟩
        exact ⟨S, ⟨hS, (Finset.mem_sdiff.1 hxA).1⟩, rfl⟩
      · rintro ⟨S, ⟨hS, hxS⟩, rfl⟩
        exact ⟨⟨S, hS, rfl⟩, Finset.mem_sdiff.2 ⟨hxS, hx⟩⟩
    have hinj2 : Set.InjOn (fun S : Finset α => S \ X) (containing R x : Set (Finset α)) := by
      intro S hS S' hS' h
      exact hinj (Finset.mem_filter.1 hS).1 (Finset.mem_filter.1 hS').1 h
    have h2 : containing (F \ R) x = containing F x \ containing R x := by
      ext A
      simp only [containing, Finset.mem_filter, Finset.mem_sdiff]
      tauto
    have hsub : containing R x ⊆ containing F x := by
      intro A hA
      simp only [containing, Finset.mem_filter] at hA ⊢
      exact ⟨hRF hA.1, hA.2⟩
    have hle2 := Finset.card_le_card hsub
    rw [h1, Finset.card_image_of_injOn hinj2, h2, Finset.card_sdiff_of_subset hsub]
    omega
