import OMAStatements.S_mo_194567
import Mathlib

open OMA.S_mo_194567

theorem OMA.solution : type_of% @OMA.S_mo_194567.main := by
  intro V _ _ G _ h v
  refine ⟨?_, fun w => ?_⟩
  · rw [SimpleGraph.card_neighborSet_eq_degree]; exact h.regular v
  · rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_eq_nat_card]
    rw [← h.of_adj v w w.2, Fintype.card_eq_nat_card]
    apply Nat.card_congr
    exact
      { toFun := fun u => ⟨u.1.1, by
          have hu := u.2
          simp only [SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj] at hu
          exact ⟨u.1.2, hu⟩⟩
        invFun := fun u => ⟨⟨u.1, u.2.1⟩, by
          simpa [SimpleGraph.mem_neighborSet] using u.2.2⟩
        left_inv := fun u => rfl
        right_inv := fun u => rfl }
