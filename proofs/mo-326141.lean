import OMAStatements.S_mo_326141
import Mathlib

open OMA.S_mo_326141

namespace MO326141

variable {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]

/-- A linear extension of the order, viewed as a map into a linear order. -/
noncomputable def e (x : α) : LinearExtension α := toLinearExtension x

omit [Fintype α] [DecidableEq α] in
theorem e_mono {x y : α} (h : x ≤ y) : e x ≤ e y := toLinearExtension.monotone h

omit [Fintype α] [DecidableEq α] in
theorem e_inj {x y : α} (h : e x = e y) : x = y := h

open Classical in
/-- The upper set of `x` (or everything, for `none`) cut to the tail of the linear extension
starting at `y`. -/
noncomputable def H (o : Option α) (y : α) : Finset α :=
  Finset.univ.filter (fun z => (∀ x ∈ o, x ≤ z) ∧ e y ≤ e z)

theorem mem_H {o : Option α} {y z : α} : z ∈ H o y ↔ (∀ x ∈ o, x ≤ z) ∧ e y ≤ e z := by
  classical
  simp [H]

variable (α) in
/-- The family: the empty set together with all `H o y`. -/
noncomputable def Fam : Finset (Finset α) :=
  insert ∅ ((Finset.univ : Finset (Option α × α)).image (fun p => H p.1 p.2))

theorem mem_fam (o : Option α) (y : α) : H o y ∈ Fam α := by
  unfold Fam
  exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(o, y), Finset.mem_univ _, rfl⟩)

theorem empty_mem_fam : (∅ : Finset α) ∈ Fam α := by
  unfold Fam
  exact Finset.mem_insert_self _ _

theorem upper_H (o : Option α) (y : α) : IsUpperSet ((H o y : Finset α) : Set α) := by
  intro a b hab ha
  rw [Finset.mem_coe, mem_H] at ha ⊢
  exact ⟨fun x hx => le_trans (ha.1 x hx) hab, le_trans ha.2 (e_mono hab)⟩

theorem split_H (o : Option α) (y : α) :
    H o y = ∅ ∨ (∃ x ∈ H o y, ∀ z ∈ H o y, x ≤ z) ∨
      ∃ V ∈ Fam α, ∃ W ∈ Fam α, V ⊂ H o y ∧ W ⊂ H o y ∧ V ∪ W = H o y ∧ V ∩ W ∈ Fam α := by
  rcases (H o y).eq_empty_or_nonempty with h | hne
  · exact Or.inl h
  obtain ⟨m, hmU, hmin⟩ := Finset.exists_min_image (H o y) e hne
  by_cases hall : ∀ z ∈ H o y, m ≤ z
  · exact Or.inr (Or.inl ⟨m, hmU, hall⟩)
  right; right
  simp only [not_forall, exists_prop] at hall
  obtain ⟨w, hwU, hmw⟩ := hall
  have hlt : e m < e w := lt_of_le_of_ne (hmin w hwU) (fun h => hmw (e_inj h ▸ le_refl _))
  classical
  have hne' : (Finset.univ.filter (fun z => e m < e z)).Nonempty :=
    ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩⟩
  obtain ⟨m', hm'1, hm'min⟩ := Finset.exists_min_image _ e hne'
  have hmm' : e m < e m' := (Finset.mem_filter.1 hm'1).2
  have key : ∀ z, e m < e z → e m' ≤ e z := fun z h =>
    hm'min z (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hmU' := mem_H.1 hmU
  have sub1 : H (some m) m ⊆ H o y := by
    intro z hz
    rw [mem_H] at hz ⊢
    have hmz : m ≤ z := hz.1 m rfl
    exact ⟨fun x hx => le_trans (hmU'.1 x hx) hmz, le_trans hmU'.2 hz.2⟩
  have sub2 : H o m' ⊆ H o y := by
    intro z hz
    rw [mem_H] at hz ⊢
    exact ⟨hz.1, le_trans hmU'.2 (le_trans hmm'.le hz.2)⟩
  refine ⟨H (some m) m, mem_fam _ _, H o m', mem_fam _ _, ?_, ?_, ?_, ?_⟩
  · rw [Finset.ssubset_iff_of_subset sub1]
    refine ⟨w, hwU, fun hw => hmw ((mem_H.1 hw).1 m rfl)⟩
  · rw [Finset.ssubset_iff_of_subset sub2]
    exact ⟨m, hmU, fun hm => absurd (mem_H.1 hm).2 (not_le.2 hmm')⟩
  · ext z
    rw [Finset.mem_union]
    constructor
    · rintro (hz | hz)
      · exact sub1 hz
      · exact sub2 hz
    · intro hz
      rcases eq_or_lt_of_le (hmin z hz) with h | h
      · left
        rw [← e_inj h, mem_H]
        exact ⟨fun x hx => (by cases hx; exact le_refl _), le_refl _⟩
      · right
        rw [mem_H]
        exact ⟨(mem_H.1 hz).1, key z h⟩
  · have : H (some m) m ∩ H o m' = H (some m) m' := by
      ext z
      rw [Finset.mem_inter, mem_H, mem_H, mem_H]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1.1, h2.2⟩
      · rintro ⟨h1, h2⟩
        have hmz : m ≤ z := h1 m rfl
        exact ⟨⟨h1, le_trans hmm'.le h2⟩, fun x hx => le_trans (hmU'.1 x hx) hmz, h2⟩
    rw [this]
    exact mem_fam _ _

theorem card_fam : (Fam α).card ≤ (Fintype.card α + 1) ^ 2 := by
  unfold Fam
  refine le_trans (Finset.card_insert_le _ _) ?_
  have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Option α × α)))
    (f := fun p => H p.1 p.2)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_option] at h1
  nlinarith

end MO326141

open MO326141 in
theorem OMA.solution : type_of% @OMA.S_mo_326141.main := by
  intro α _ _ _
  refine ⟨Fam α, card_fam, ⟨?_, ?_, ?_⟩⟩
  · rcases (Finset.univ : Finset α).eq_empty_or_nonempty with h | hne
    · rw [h]; exact empty_mem_fam
    · obtain ⟨m, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset α) e hne
      have : (Finset.univ : Finset α) = H none m := by
        ext z
        rw [mem_H]
        simp only [Finset.mem_univ, true_iff]
        exact ⟨fun x hx => (by cases hx), hmin z (Finset.mem_univ _)⟩
      rw [this]; exact mem_fam _ _
  · intro U hU
    unfold Fam at hU
    rcases Finset.mem_insert.1 hU with h | h
    · rw [h, Finset.coe_empty]; exact isUpperSet_empty
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h
      exact upper_H _ _
  · intro U hU
    unfold Fam at hU
    rcases Finset.mem_insert.1 hU with h | h
    · exact Or.inl h
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h
      exact split_H _ _
