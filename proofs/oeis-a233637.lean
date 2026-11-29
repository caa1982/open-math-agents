import OMAStatements.S_oeis_a233637
import Mathlib

open OMA.S_oeis_a233637

namespace P233637

abbrev Col := Fin 2 → Fin 3

def V (m : ℕ) (f : Fin (m + 1) → Col) : Prop := ∀ j : Fin m, BlockOK (f j.castSucc) (f j.succ)

instance (m : ℕ) (f : Fin (m + 1) → Col) : Decidable (V m f) := by unfold V; infer_instance

theorem card_eq (m : ℕ) : a m = ∑ f : Fin (m + 1) → Col, if V m f then 1 else 0 := by
  unfold a
  rw [Fintype.card_subtype, Finset.card_filter]
  rfl

theorem V_cons (m : ℕ) (r : Col) (y : Fin (m + 1) → Col) :
    V (m + 1) (Fin.cons r y : Fin (m + 2) → Col) ↔ BlockOK r (y 0) ∧ V m y := by
  unfold V
  rw [Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc]

theorem sum_cons {n : ℕ} (F : (Fin (n + 1) → Col) → ℕ) :
    ∑ f, F f = ∑ x : Col, ∑ g : Fin n → Col, F (Fin.cons x g) := by
  rw [← (Fin.consEquiv (fun _ => Col)).sum_comp, Fintype.sum_prod_type]
  rfl

def H (m : ℕ) (r : Col) : ℕ :=
  ∑ y : Fin m → Col, if V m (Fin.cons r y : Fin (m + 1) → Col) then 1 else 0

theorem H_succ (m : ℕ) (r : Col) :
    H (m + 1) r = ∑ s, if BlockOK r s then H m s else 0 := by
  rw [H, sum_cons]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : BlockOK r s
  · rw [if_pos hs, H]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [V_cons, Fin.cons_zero, hs, true_and]
  · rw [if_neg hs]
    refine Finset.sum_eq_zero fun z _ => ?_
    simp [V_cons, Fin.cons_zero, hs]

theorem H0 (r : Col) : H 0 r = 1 := by
  rw [H, Fintype.sum_unique, if_pos]
  intro i
  exact i.elim0

def G : ℕ → Col → ℕ
  | 0, _ => 1
  | m + 1, r => ∑ s, if BlockOK r s then G m s else 0

theorem HG (m : ℕ) : H m = G m := by
  induction m with
  | zero => funext r; rw [H0]; rfl
  | succ m ih => funext r; rw [H_succ, ih]; rfl

theorem a_eq (m : ℕ) : a m = ∑ r, G m r := by
  rw [card_eq, sum_cons]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← HG]
  rfl

theorem base : ∀ s, G 3 s = 2 * G 2 s + 6 * G 1 s := by decide

theorem rec3 (m : ℕ) : ∀ s, G (m + 3) s = 2 * G (m + 2) s + 6 * G (m + 1) s := by
  induction m with
  | zero => exact base
  | succ m ih =>
    intro s
    show (∑ t, if BlockOK s t then G (m + 3) t else 0) =
      2 * (∑ t, if BlockOK s t then G (m + 2) t else 0) + 6 * (∑ t, if BlockOK s t then G (m + 1) t else 0)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · exact ih t
    · rfl

end P233637

open P233637 in
theorem OMA.solution : type_of% @OMA.S_oeis_a233637.main := by
  refine ⟨?_, ?_, ?_⟩
  · rw [a_eq]; decide
  · rw [a_eq]; decide
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, a_eq, a_eq, a_eq,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => rec3 m s
