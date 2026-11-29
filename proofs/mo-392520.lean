import OMAStatements.S_mo_392520
import Mathlib

open OMA.S_mo_392520

def R (k : ℕ) (a b : Fin k → ℕ) : Prop :=
  (∀ i, a i ≤ b i) ∨ (∑ i, a i < ∑ i, b i ∧ ∀ i, 1 ≤ b i)

theorem R_sum {k : ℕ} {a b : Fin k → ℕ} (h : R k a b) : ∑ i, a i ≤ ∑ i, b i := by
  rcases h with h | h
  · exact Finset.sum_le_sum fun i _ => h i
  · exact h.1.le

def PO (k : ℕ) : PartialOrder (Fin k → ℕ) where
  le := R k
  lt a b := R k a b ∧ ¬ R k b a
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl a := Or.inl fun i => le_rfl
  le_trans a b c hab hbc := by
    rcases hab with h1 | h1
    · rcases hbc with h2 | h2
      · exact Or.inl fun i => (h1 i).trans (h2 i)
      · exact Or.inr ⟨lt_of_le_of_lt (Finset.sum_le_sum fun i _ => h1 i) h2.1, h2.2⟩
    · have := R_sum hbc
      rcases hbc with h2 | h2
      · exact Or.inr ⟨lt_of_lt_of_le h1.1 this, fun i => (h1.2 i).trans (h2 i)⟩
      · exact Or.inr ⟨h1.1.trans h2.1, h2.2⟩
  le_antisymm a b hab hba := by
    have s1 := R_sum hab
    have s2 := R_sum hba
    rcases hab with h1 | h1
    · rcases hba with h2 | h2
      · exact funext fun i => le_antisymm (h1 i) (h2 i)
      · omega
    · omega

theorem OMA.solution : type_of% @OMA.S_mo_392520.main := by
  intro n
  refine ⟨PO (n + 2), fun a => Or.inl fun i => Nat.zero_le _, ?_, ?_⟩
  · intro a b c d hab hcd
    show R _ _ _
    have hab' : R _ a b := hab
    have hcd' : R _ c d := hcd
    have s1 := R_sum hab'
    have s2 := R_sum hcd'
    rcases hab' with h1 | h1
    · rcases hcd' with h2 | h2
      · exact Or.inl fun i => Nat.add_le_add (h1 i) (h2 i)
      · refine Or.inr ⟨?_, fun i => le_add_left (h2.2 i)⟩
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        omega
    · refine Or.inr ⟨?_, fun i => le_add_right (h1.2 i)⟩
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      omega
  · refine ⟨fun i => if i = 0 then 1 else 0, fun i => if i = 1 then 2 else 0, fun _ => 1, ?_, ?_⟩
    · show R _ _ _
      refine Or.inr ⟨?_, fun i => by simp⟩
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq']
    · show ¬ R _ _ _
      rintro (h | h)
      · have := h 0
        simp at this
      · have := h.2 0
        simp at this
