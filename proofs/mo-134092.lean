import OMAStatements.S_mo_134092
import Mathlib

open OMA.S_mo_134092

theorem OMA.S_mo_134092.key_aux {r : ℕ} (bi yi : Bool) (c : Fin r → ℝ) (ai : Fin r → Bool) :
    (bit yi = bit bi + ∑ j, c j * (bit (ai j) - bit bi)) ↔
      bit (flip bi yi) = ∑ j, c j * bit (flip bi (ai j)) := by
  cases bi
  · simp [bit, flip]
  · have h : ∀ j, c j * (bit (ai j) - bit true) = -(c j * bit (flip true (ai j))) := by
      intro j; cases ai j <;> simp [bit, flip]
    simp only [h, Finset.sum_neg_distrib]
    cases yi <;> simp [bit, flip] <;> constructor <;> intro <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_134092.main := by
  intro D r b a y
  classical
  constructor
  · rintro ⟨c, hc⟩
    have hc' : ∀ i, bit (flip (b i) (y i)) = ∑ j, c j * bit (profile b a i j) :=
      fun i => (OMA.S_mo_134092.key_aux (b i) (y i) c (fun j => a j i)).mp (hc i)
    refine ⟨fun p => decide (∑ j, c j * bit (p j) = 1), c, ?_, ?_⟩
    · intro i
      show decide (∑ j, c j * bit (profile b a i j) = 1) = _
      rw [← hc' i]
      cases flip (b i) (y i) <;> simp [bit]
    · rintro p ⟨i, rfl⟩
      show bit (decide (∑ j, c j * bit (profile b a i j) = 1)) = _
      rw [← hc' i]
      cases flip (b i) (y i) <;> simp [bit]
  · rintro ⟨t, c, ht, hc⟩
    refine ⟨c, fun i => (OMA.S_mo_134092.key_aux (b i) (y i) c (fun j => a j i)).mpr ?_⟩
    rw [← ht i]
    exact hc _ ⟨i, rfl⟩
