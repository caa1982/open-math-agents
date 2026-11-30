import OMAStatements.S_mo_218827
import Mathlib

open OMA.S_mo_218827

theorem OMA.solution : type_of% @OMA.S_mo_218827.main := by
  intro steps hs hsum
  have key : ∀ l : List (ℤ × ℤ), (∀ v ∈ l, v = (1,0) ∨ v = (-1,0) ∨ v = (0,1) ∨ v = (0,-1)) →
      ((l.map (fun v => v.1 + v.2)).sum - l.length) % 2 = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := h a (by simp)
      have := ih (fun v hv => h v (by simp [hv]))
      push_cast
      generalize (l.map (fun v => v.1 + v.2)).sum = s at this ⊢
      rcases ha with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  have := key steps hs
  rw [hsum] at this
  omega
