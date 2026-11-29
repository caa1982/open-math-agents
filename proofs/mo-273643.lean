import OMAStatements.S_mo_273643
import Mathlib

open OMA.S_mo_273643

theorem OMA.solution : type_of% @OMA.S_mo_273643.main := by
  intro M N d A hA rows
  refine ⟨(rows.biUnion (fun i => (Finset.univ : Finset (Fin N)).filter (fun j => A i j = true)))ᶜ, ?_, ?_⟩
  · rw [Finset.card_compl, Fintype.card_fin]
    have h1 := Finset.card_biUnion_le (s := rows)
      (t := fun i => (Finset.univ : Finset (Fin N)).filter (fun j => A i j = true))
    have h2 := Finset.sum_le_card_nsmul rows
      (fun i => ((Finset.univ : Finset (Fin N)).filter (fun j => A i j = true)).card) d
      (fun i _ => hA i)
    rw [smul_eq_mul] at h2
    omega
  · intro i hi j hj
    rw [Finset.mem_compl, Finset.mem_biUnion] at hj
    push_neg at hj
    have := hj i hi
    simpa using this
