import OMAStatements.S_mo_436232
import Mathlib

open OMA.S_mo_436232

theorem hv_search_iff : ∀ (k : ℕ) (rows : List (Row k)) (b : ℕ) (v : Fin k → ℤ),
    (∀ r ∈ rows, 0 < r.1) → (search rows b v = true ↔ feasible rows b v) := by
  intro k rows
  induction rows with
  | nil =>
    intro b v _
    simp [search, feasible]
  | cons r rs ih =>
    intro b v hpos
    obtain ⟨d, w⟩ := r
    have hd : 0 < d := hpos (d, w) (by simp)
    have hrs : ∀ r ∈ rs, 0 < r.1 := fun r hr => hpos r (by simp [hr])
    simp only [search, feasible, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨m, hm, hs⟩
      refine ⟨m, ?_, (ih _ _ hrs).1 hs⟩
      have : m ≤ b / d := by omega
      exact (Nat.le_div_iff_mul_le hd).1 this
    · rintro ⟨m, hm, hf⟩
      refine ⟨m, ?_, (ih _ _ hrs).2 hf⟩
      have : m ≤ b / d := (Nat.le_div_iff_mul_le hd).2 hm
      omega

theorem OMA.solution : type_of% @OMA.S_mo_436232.main := by
  have hpos : ∀ r ∈ seven, 0 < r.1 := by decide
  refine ⟨hv_search_iff, ?_, ?_⟩
  · rw [← hv_search_iff 14 seven 15 0 hpos]
    decide +kernel
  · rw [← hv_search_iff 14 seven 16 0 hpos]
    decide +kernel
