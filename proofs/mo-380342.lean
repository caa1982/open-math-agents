import OMAStatements.S_mo_380342
import Mathlib

open OMA.S_mo_380342

theorem OMA.solution : type_of% @OMA.S_mo_380342.main := by
  intro L r hr hL
  have hs : {x : ℝ | x ∈ Set.Ioo 0 L ∧ min |x| |x-L| < r} = Set.Ioo 0 r ∪ Set.Ioo (L-r) L := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_Ioo, Set.mem_union, min_lt_iff]
    constructor
    · rintro ⟨⟨h0, hL'⟩, h | h⟩
      · left; rw [abs_of_pos h0] at h; exact ⟨h0, h⟩
      · right; rw [abs_of_neg (by linarith)] at h; constructor <;> linarith
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact ⟨⟨h0, by linarith⟩, Or.inl (by rw [abs_of_pos h0]; exact h1)⟩
      · exact ⟨⟨by linarith, h1⟩, Or.inr (by rw [abs_of_neg (by linarith)]; linarith)⟩
  rw [hs, MeasureTheory.measure_union (Set.disjoint_left.2 fun x h1 h2 => by
      simp only [Set.mem_Ioo] at h1 h2; linarith) measurableSet_Ioo, Real.volume_Ioo,
    Real.volume_Ioo, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  ring
