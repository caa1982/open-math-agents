import OMAStatements.S_mo_437069
import Mathlib

open OMA.S_mo_437069

theorem OMA.solution : type_of% @OMA.S_mo_437069.main := by
  intro V _ _ G _ k hk v r
  induction r with
  | zero => simp [ball]
  | succ r ih =>
    rw [ball]
    calc _ ≤ (ball G v r).card + ((ball G v r).biUnion
          (fun x => Finset.univ.filter (G.Adj x))).card := Finset.card_union_le _ _
      _ ≤ (ball G v r).card + (ball G v r).card * k := by
          gcongr
          exact Finset.card_biUnion_le_card_mul _ _ _ (fun x _ => hk x)
      _ = (ball G v r).card * (k + 1) := by ring
      _ ≤ (k + 1) ^ r * (k + 1) := by gcongr
      _ = (k + 1) ^ (r + 1) := by ring
