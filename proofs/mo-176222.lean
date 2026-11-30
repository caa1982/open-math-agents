import OMAStatements.S_mo_176222
import Mathlib

open OMA.S_mo_176222

theorem OMA.solution : type_of% @OMA.S_mo_176222.main := by
  have h1 : ∀ n, rowCount n = 1 := by
    intro n
    classical
    unfold rowCount
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨id, strictMono_id⟩, fun y => Subtype.ext ?_⟩
    have hs : Function.Surjective y.1 := Finite.injective_iff_surjective.1 y.2.injective
    exact (StrictMono.range_inj y.2 strictMono_id).1 (by rw [hs.range_eq, Set.range_id])
  refine ⟨h1, fun q hq => ?_⟩
  simp only [h1, Nat.cast_one, one_mul]
  rw [tsum_geometric_of_norm_lt_one hq, one_div]
