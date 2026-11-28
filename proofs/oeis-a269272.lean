import OMAStatements.S_oeis_a269272
import Mathlib

open Finset

namespace A269272P
open OMA.S_oeis_a269272

abbrev Row := Fin 4 → Fin 4

def t3 (x y : Fin 4) : ℕ := if (x : ℕ) + (y : ℕ) = 3 then 1 else 0

def hb (w : Row) : ℕ := t3 (w 0) (w 1) + t3 (w 1) (w 2) + t3 (w 2) (w 3)

theorem hb_eq (w : Row) :
    (univ.filter fun j : Fin 3 => (w j.castSucc : ℕ) + (w j.succ : ℕ) = 3).card = hb w := by
  rw [card_filter, Fin.sum_univ_three]
  rfl

theorem ab_eq (u w : Row) :
    (univ.filter fun j : Fin 3 => (u j.succ : ℕ) + (w j.castSucc : ℕ) = 3).card =
      t3 (u 1) (w 0) + t3 (u 2) (w 1) + t3 (u 3) (w 2) := by
  rw [card_filter, Fin.sum_univ_three]
  rfl

theorem P0 (x : Fin 1 → Row) : pairsTotallingThree 0 x = hb (x 0) := by
  rw [pairsTotallingThree, ← hb_eq]
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_empty, add_zero]
  rfl

theorem Psnoc (m : ℕ) (x : Fin (m + 1) → Row) (w : Row) :
    pairsTotallingThree (m + 1) (Fin.snoc x w : Fin (m + 2) → Row) =
      pairsTotallingThree m x + hb w +
        (t3 (x (Fin.last m) 1) (w 0) + t3 (x (Fin.last m) 2) (w 1) + t3 (x (Fin.last m) 3) (w 2)) := by
  rw [← hb_eq, ← ab_eq]
  simp only [pairsTotallingThree, Finset.card_filter, Fintype.sum_prod_type]
  have h1 : (∑ i : Fin (m + 2), ∑ j : Fin 3, if ((Fin.snoc x w : Fin (m + 2) → Row) i j.castSucc : ℕ) +
      ((Fin.snoc x w : Fin (m + 2) → Row) i j.succ : ℕ) = 3 then 1 else 0) =
      (∑ i : Fin (m + 1), ∑ j : Fin 3, if (x i j.castSucc : ℕ) + (x i j.succ : ℕ) = 3 then 1 else 0) +
      ∑ j : Fin 3, if (w j.castSucc : ℕ) + (w j.succ : ℕ) = 3 then 1 else 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have h2 : (∑ i : Fin (m + 1), ∑ j : Fin 3,
      if ((Fin.snoc x w : Fin (m + 2) → Row) i.castSucc j.succ : ℕ) +
      ((Fin.snoc x w : Fin (m + 2) → Row) i.succ j.castSucc : ℕ) = 3 then 1 else 0) =
      (∑ i : Fin m, ∑ j : Fin 3, if (x i.castSucc j.succ : ℕ) + (x i.succ j.castSucc : ℕ) = 3 then 1
        else 0) +
      ∑ j : Fin 3, if (x (Fin.last m) j.succ : ℕ) + (w j.castSucc : ℕ) = 3 then 1 else 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_last]
  rw [h1, h2]
  ring

abbrev Ph := Option (Fin 4 × Fin 4 × Fin 4 × Fin 2)

def mk (a b c : Fin 4) (e : ℕ) : Ph := if h : e < 2 then some (a, b, c, ⟨e, h⟩) else none

def phi {m : ℕ} (x : Fin (m + 1) → Row) : Ph :=
  mk (x (Fin.last m) 1) (x (Fin.last m) 2) (x (Fin.last m) 3) (pairsTotallingThree m x)

def dl : Ph → Row → Ph
  | none, _ => none
  | some (a, b, c, e), w =>
    mk (w 1) (w 2) (w 3) (e.val + hb w + (t3 a (w 0) + t3 b (w 1) + t3 c (w 2)))

theorem phi_snoc {m : ℕ} (x : Fin (m + 1) → Row) (w : Row) :
    phi (Fin.snoc x w : Fin (m + 2) → Row) = dl (phi x) w := by
  unfold phi
  rw [Psnoc, Fin.snoc_last]
  by_cases h : pairsTotallingThree m x < 2
  · have e : mk (x (Fin.last m) 1) (x (Fin.last m) 2) (x (Fin.last m) 3) (pairsTotallingThree m x) =
        some (x (Fin.last m) 1, x (Fin.last m) 2, x (Fin.last m) 3, ⟨_, h⟩) := dif_pos h
    rw [e]
    rfl
  · have e : mk (x (Fin.last m) 1) (x (Fin.last m) 2) (x (Fin.last m) 3) (pairsTotallingThree m x) =
        none := dif_neg h
    rw [e]
    exact dif_neg (by omega)

def pat (a b c : Fin 4) : Fin 5 :=
  if a = Fin.rev b then (if Fin.rev b = c then 0 else 1)
  else if Fin.rev b = c then 2 else if a = c then 3 else 4

abbrev Sg := Option (Fin 5 × Fin 2)

def pi : Ph → Sg
  | none => none
  | some (a, b, c, e) => some (pat a b c, e)

def Q0 : Equiv.Perm (Fin 4) := ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩

def Q1 : Equiv.Perm (Fin 4) := ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩

def Q2 : Equiv.Perm (Fin 4) := ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩

def Q3 : Equiv.Perm (Fin 4) := ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩

def Q4 : Equiv.Perm (Fin 4) := ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩

def Q5 : Equiv.Perm (Fin 4) := ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩

def Q6 : Equiv.Perm (Fin 4) := ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩

def Q7 : Equiv.Perm (Fin 4) := ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩

def Q8 : Equiv.Perm (Fin 4) := ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩

def Q9 : Equiv.Perm (Fin 4) := ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩

def Q10 : Equiv.Perm (Fin 4) := ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩

def Q11 : Equiv.Perm (Fin 4) := ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩

def Q12 : Equiv.Perm (Fin 4) := ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩

def Q13 : Equiv.Perm (Fin 4) := ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩

def Q14 : Equiv.Perm (Fin 4) := ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩

def Q15 : Equiv.Perm (Fin 4) := ⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩

def Q16 : Equiv.Perm (Fin 4) := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

def Q17 : Equiv.Perm (Fin 4) := ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩

def Q18 : Equiv.Perm (Fin 4) := ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩

def Q19 : Equiv.Perm (Fin 4) := ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩

def Q20 : Equiv.Perm (Fin 4) := ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩

def Q21 : Equiv.Perm (Fin 4) := ⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩

def Q22 : Equiv.Perm (Fin 4) := ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩

def Q23 : Equiv.Perm (Fin 4) := ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩

def qt (a b c : Fin 4) : Equiv.Perm (Fin 4) := ![![![Q0, Q0, Q2, Q0], ![Q1, Q1, Q1, Q4], ![Q3, Q3, Q3, Q5], ![Q0, Q0, Q2, Q4]], ![![Q6, Q6, Q8, Q6], ![Q7, Q7, Q7, Q10], ![Q6, Q6, Q8, Q10], ![Q9, Q9, Q9, Q11]], ![![Q12, Q14, Q12, Q12], ![Q12, Q14, Q12, Q16], ![Q13, Q13, Q13, Q16], ![Q15, Q15, Q15, Q17]], ![![Q18, Q20, Q22, Q18], ![Q18, Q20, Q18, Q18], ![Q19, Q19, Q22, Q19], ![Q21, Q21, Q23, Q21]]] a b c

def repa : Fin 5 → Fin 4 := ![0, 0, 0, 0, 0]

def repb : Fin 5 → Fin 4 := ![3, 3, 0, 0, 0]

def repc : Fin 5 → Fin 4 := ![0, 1, 3, 0, 1]

def rep : Sg → Ph
  | none => none
  | some (k, e) => some (repa k, repb k, repc k, e)

def act (q : Equiv.Perm (Fin 4)) : Row ≃ Row :=
  Equiv.piCongrRight fun j : Fin 4 =>
    if j.val % 2 = 1 then q else Fin.revPerm.trans (q.trans Fin.revPerm)

theorem t3_eq (x y : Fin 4) : t3 x y = if y = Fin.rev x then 1 else 0 := by
  revert x y; decide

theorem act_apply (q : Equiv.Perm (Fin 4)) (w : Row) (j : Fin 4) :
    act q w j = if j.val % 2 = 1 then q (w j) else Fin.rev (q (Fin.rev (w j))) := by
  unfold act
  rw [Equiv.piCongrRight_apply, Pi.map_apply]
  split_ifs <;> rfl

theorem rev_iff (x y : Fin 4) : Fin.rev x = y ↔ x = Fin.rev y :=
  ⟨fun h => by rw [← h, Fin.rev_rev], fun h => by rw [h, Fin.rev_rev]⟩

theorem Le (q : Equiv.Perm (Fin 4)) (a a0 x : Fin 4) (h : q a0 = a) :
    t3 a (Fin.rev (q (Fin.rev x))) = t3 a0 x := by
  rw [t3_eq, t3_eq, ← h]
  simp only [Fin.rev_inj, EmbeddingLike.apply_eq_iff_eq, rev_iff]

theorem Lo (q : Equiv.Perm (Fin 4)) (b b0 x : Fin 4) (h : q (Fin.rev b0) = Fin.rev b) :
    t3 b (q x) = t3 b0 x := by
  rw [t3_eq, t3_eq, ← h]
  simp only [EmbeddingLike.apply_eq_iff_eq]

theorem Heo (q : Equiv.Perm (Fin 4)) (x y : Fin 4) :
    t3 (Fin.rev (q (Fin.rev x))) (q y) = t3 x y := by
  rw [t3_eq, t3_eq, Fin.rev_rev]
  simp only [EmbeddingLike.apply_eq_iff_eq]

theorem Hoe (q : Equiv.Perm (Fin 4)) (x y : Fin 4) :
    t3 (q x) (Fin.rev (q (Fin.rev y))) = t3 x y := by
  rw [t3_eq, t3_eq]
  simp only [Fin.rev_inj, EmbeddingLike.apply_eq_iff_eq, rev_iff]

theorem Hpat (q : Equiv.Perm (Fin 4)) (x y z : Fin 4) :
    pat (q x) (Fin.rev (q (Fin.rev y))) (q z) = pat x y z := by
  simp only [pat, Fin.rev_rev, EmbeddingLike.apply_eq_iff_eq]

theorem hq : ∀ a b c : Fin 4, qt a b c (repa (pat a b c)) = a ∧
    qt a b c (Fin.rev (repb (pat a b c))) = Fin.rev b ∧ qt a b c (repc (pat a b c)) = c := by
  decide

theorem hsig (a b c : Fin 4) (e : Fin 2) (w : Row) :
    pi (dl (some (a, b, c, e)) (act (qt a b c) w)) = pi (dl (rep (pi (some (a, b, c, e)))) w) := by
  obtain ⟨h1, h2, h3⟩ := hq a b c
  simp only [dl, pi, rep, hb, act_apply, Fin.isValue]
  norm_num
  rw [Le _ _ _ _ h1, Lo _ _ _ _ h2, Le _ _ _ _ h3, Heo, Hoe, Heo]
  simp only [mk]
  split_ifs <;> simp only [Hpat]

def N (y : Ph) (k : Sg) : ℕ := (univ.filter fun w : Row => pi (dl y w) = k).card

theorem hN (y : Ph) (k : Sg) : N y k = N (rep (pi y)) k := by
  rcases y with _ | ⟨a, b, c, e⟩
  · rfl
  · unfold N
    rw [card_filter, card_filter, ← (act (qt a b c)).sum_comp]
    simp only [hsig]

def C (n : ℕ) (k : Sg) : ℕ := (univ.filter fun x : Fin (n + 1) → Row => pi (phi x) = k).card

theorem sum_pp {n : ℕ} (F : Sg → ℕ) :
    ∑ x : Fin (n + 1) → Row, F (pi (phi x)) = ∑ k, C n k * F k := by
  rw [← Finset.sum_fiberwise univ (fun x : Fin (n + 1) → Row => pi (phi x))]
  refine sum_congr rfl fun k _ => ?_
  rw [C, ← smul_eq_mul, ← Finset.sum_const]
  exact sum_congr rfl fun f hf => by rw [(mem_filter.1 hf).2]

theorem C_succ (n : ℕ) (k' : Sg) : C (n + 1) k' = ∑ k, N (rep k) k' * C n k := by
  rw [C, card_filter, ← (Fin.snocEquiv (fun _ => Row)).sum_comp, Fintype.sum_prod_type]
  have e : ∀ (w : Row) (y : Fin (n + 1) → Row),
      (Fin.snocEquiv (fun _ => Row)) (w, y) = Fin.snoc y w := fun _ _ => rfl
  simp only [e, phi_snoc]
  rw [Finset.sum_comm]
  have h2 : ∀ y : Fin (n + 1) → Row,
      ∑ w : Row, (if pi (dl (phi y) w) = k' then 1 else 0) = N (rep (pi (phi y))) k' :=
    fun y => by rw [← hN, N, card_filter]
  simp only [h2]
  rw [sum_pp (fun k => N (rep k) k')]
  exact sum_congr rfl fun k _ => mul_comm _ _

theorem C0 (k : Sg) :
    C 0 k = (univ.filter fun w : Row => pi (mk (w 1) (w 2) (w 3) (hb w)) = k).card := by
  have phi1 : ∀ w : Row, phi ((Equiv.funUnique (Fin 1) Row).symm w) = mk (w 1) (w 2) (w 3) (hb w) := by
    intro w
    unfold phi
    rw [P0]
    rfl
  rw [C, card_filter, card_filter, ← (Equiv.funUnique (Fin 1) Row).symm.sum_comp]
  simp only [phi1]

theorem P_0_0 (n : ℕ) : C (n + 1) (some (0, 0) : Sg) = 0 := by
  have q0 : N (rep none) (some (0, 0) : Sg) = 0 := by decide
  have q1 : N (rep (some (0, 0) : Sg)) (some (0, 0) : Sg) = 0 := by decide
  have q2 : N (rep (some (0, 1) : Sg)) (some (0, 0) : Sg) = 0 := by decide
  have q3 : N (rep (some (1, 0) : Sg)) (some (0, 0) : Sg) = 0 := by decide
  have q4 : N (rep (some (1, 1) : Sg)) (some (0, 0) : Sg) = 0 := by decide
  have q5 : N (rep (some (2, 0) : Sg)) (some (0, 0) : Sg) = 0 := by decide
  have q6 : N (rep (some (2, 1) : Sg)) (some (0, 0) : Sg) = 0 := by decide
  have q7 : N (rep (some (3, 0) : Sg)) (some (0, 0) : Sg) = 0 := by decide
  have q8 : N (rep (some (3, 1) : Sg)) (some (0, 0) : Sg) = 0 := by decide
  have q9 : N (rep (some (4, 0) : Sg)) (some (0, 0) : Sg) = 0 := by decide
  have q10 : N (rep (some (4, 1) : Sg)) (some (0, 0) : Sg) = 0 := by decide
  rw [C_succ, Fintype.sum_option]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_two, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10]
  ring

theorem P_0_1 (n : ℕ) : C (n + 1) (some (0, 1) : Sg) = 0 := by
  have q0 : N (rep none) (some (0, 1) : Sg) = 0 := by decide
  have q1 : N (rep (some (0, 0) : Sg)) (some (0, 1) : Sg) = 0 := by decide
  have q2 : N (rep (some (0, 1) : Sg)) (some (0, 1) : Sg) = 0 := by decide
  have q3 : N (rep (some (1, 0) : Sg)) (some (0, 1) : Sg) = 0 := by decide
  have q4 : N (rep (some (1, 1) : Sg)) (some (0, 1) : Sg) = 0 := by decide
  have q5 : N (rep (some (2, 0) : Sg)) (some (0, 1) : Sg) = 0 := by decide
  have q6 : N (rep (some (2, 1) : Sg)) (some (0, 1) : Sg) = 0 := by decide
  have q7 : N (rep (some (3, 0) : Sg)) (some (0, 1) : Sg) = 0 := by decide
  have q8 : N (rep (some (3, 1) : Sg)) (some (0, 1) : Sg) = 0 := by decide
  have q9 : N (rep (some (4, 0) : Sg)) (some (0, 1) : Sg) = 0 := by decide
  have q10 : N (rep (some (4, 1) : Sg)) (some (0, 1) : Sg) = 0 := by decide
  rw [C_succ, Fintype.sum_option]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_two, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10]
  ring

theorem P_1_0 (n : ℕ) : C (n + 1) (some (1, 0) : Sg) = 0 := by
  have q0 : N (rep none) (some (1, 0) : Sg) = 0 := by decide
  have q1 : N (rep (some (0, 0) : Sg)) (some (1, 0) : Sg) = 0 := by decide
  have q2 : N (rep (some (0, 1) : Sg)) (some (1, 0) : Sg) = 0 := by decide
  have q3 : N (rep (some (1, 0) : Sg)) (some (1, 0) : Sg) = 0 := by decide
  have q4 : N (rep (some (1, 1) : Sg)) (some (1, 0) : Sg) = 0 := by decide
  have q5 : N (rep (some (2, 0) : Sg)) (some (1, 0) : Sg) = 0 := by decide
  have q6 : N (rep (some (2, 1) : Sg)) (some (1, 0) : Sg) = 0 := by decide
  have q7 : N (rep (some (3, 0) : Sg)) (some (1, 0) : Sg) = 0 := by decide
  have q8 : N (rep (some (3, 1) : Sg)) (some (1, 0) : Sg) = 0 := by decide
  have q9 : N (rep (some (4, 0) : Sg)) (some (1, 0) : Sg) = 0 := by decide
  have q10 : N (rep (some (4, 1) : Sg)) (some (1, 0) : Sg) = 0 := by decide
  rw [C_succ, Fintype.sum_option]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_two, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10]
  ring

theorem P_1_1 (n : ℕ) : C (n + 1) (some (1, 1) : Sg) = 18 * C n (some (0, 0) : Sg) + 12 * C n (some (1, 0) : Sg) + 21 * C n (some (2, 0) : Sg) + 12 * C n (some (3, 0) : Sg) + 15 * C n (some (4, 0) : Sg) := by
  have q0 : N (rep none) (some (1, 1) : Sg) = 0 := by decide
  have q1 : N (rep (some (0, 0) : Sg)) (some (1, 1) : Sg) = 18 := by decide
  have q2 : N (rep (some (0, 1) : Sg)) (some (1, 1) : Sg) = 0 := by decide
  have q3 : N (rep (some (1, 0) : Sg)) (some (1, 1) : Sg) = 12 := by decide
  have q4 : N (rep (some (1, 1) : Sg)) (some (1, 1) : Sg) = 0 := by decide
  have q5 : N (rep (some (2, 0) : Sg)) (some (1, 1) : Sg) = 21 := by decide
  have q6 : N (rep (some (2, 1) : Sg)) (some (1, 1) : Sg) = 0 := by decide
  have q7 : N (rep (some (3, 0) : Sg)) (some (1, 1) : Sg) = 12 := by decide
  have q8 : N (rep (some (3, 1) : Sg)) (some (1, 1) : Sg) = 0 := by decide
  have q9 : N (rep (some (4, 0) : Sg)) (some (1, 1) : Sg) = 15 := by decide
  have q10 : N (rep (some (4, 1) : Sg)) (some (1, 1) : Sg) = 0 := by decide
  rw [C_succ, Fintype.sum_option]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_two, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10]
  ring

theorem P_2_0 (n : ℕ) : C (n + 1) (some (2, 0) : Sg) = 0 := by
  have q0 : N (rep none) (some (2, 0) : Sg) = 0 := by decide
  have q1 : N (rep (some (0, 0) : Sg)) (some (2, 0) : Sg) = 0 := by decide
  have q2 : N (rep (some (0, 1) : Sg)) (some (2, 0) : Sg) = 0 := by decide
  have q3 : N (rep (some (1, 0) : Sg)) (some (2, 0) : Sg) = 0 := by decide
  have q4 : N (rep (some (1, 1) : Sg)) (some (2, 0) : Sg) = 0 := by decide
  have q5 : N (rep (some (2, 0) : Sg)) (some (2, 0) : Sg) = 0 := by decide
  have q6 : N (rep (some (2, 1) : Sg)) (some (2, 0) : Sg) = 0 := by decide
  have q7 : N (rep (some (3, 0) : Sg)) (some (2, 0) : Sg) = 0 := by decide
  have q8 : N (rep (some (3, 1) : Sg)) (some (2, 0) : Sg) = 0 := by decide
  have q9 : N (rep (some (4, 0) : Sg)) (some (2, 0) : Sg) = 0 := by decide
  have q10 : N (rep (some (4, 1) : Sg)) (some (2, 0) : Sg) = 0 := by decide
  rw [C_succ, Fintype.sum_option]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_two, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10]
  ring

theorem P_2_1 (n : ℕ) : C (n + 1) (some (2, 1) : Sg) = 12 * C n (some (0, 0) : Sg) + 14 * C n (some (1, 0) : Sg) + 14 * C n (some (2, 0) : Sg) + 17 * C n (some (3, 0) : Sg) + 16 * C n (some (4, 0) : Sg) := by
  have q0 : N (rep none) (some (2, 1) : Sg) = 0 := by decide
  have q1 : N (rep (some (0, 0) : Sg)) (some (2, 1) : Sg) = 12 := by decide
  have q2 : N (rep (some (0, 1) : Sg)) (some (2, 1) : Sg) = 0 := by decide
  have q3 : N (rep (some (1, 0) : Sg)) (some (2, 1) : Sg) = 14 := by decide
  have q4 : N (rep (some (1, 1) : Sg)) (some (2, 1) : Sg) = 0 := by decide
  have q5 : N (rep (some (2, 0) : Sg)) (some (2, 1) : Sg) = 14 := by decide
  have q6 : N (rep (some (2, 1) : Sg)) (some (2, 1) : Sg) = 0 := by decide
  have q7 : N (rep (some (3, 0) : Sg)) (some (2, 1) : Sg) = 17 := by decide
  have q8 : N (rep (some (3, 1) : Sg)) (some (2, 1) : Sg) = 0 := by decide
  have q9 : N (rep (some (4, 0) : Sg)) (some (2, 1) : Sg) = 16 := by decide
  have q10 : N (rep (some (4, 1) : Sg)) (some (2, 1) : Sg) = 0 := by decide
  rw [C_succ, Fintype.sum_option]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_two, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10]
  ring

theorem P_3_0 (n : ℕ) : C (n + 1) (some (3, 0) : Sg) = 12 * C n (some (0, 0) : Sg) + 14 * C n (some (1, 0) : Sg) + 14 * C n (some (2, 0) : Sg) + 17 * C n (some (3, 0) : Sg) + 16 * C n (some (4, 0) : Sg) := by
  have q0 : N (rep none) (some (3, 0) : Sg) = 0 := by decide
  have q1 : N (rep (some (0, 0) : Sg)) (some (3, 0) : Sg) = 12 := by decide
  have q2 : N (rep (some (0, 1) : Sg)) (some (3, 0) : Sg) = 0 := by decide
  have q3 : N (rep (some (1, 0) : Sg)) (some (3, 0) : Sg) = 14 := by decide
  have q4 : N (rep (some (1, 1) : Sg)) (some (3, 0) : Sg) = 0 := by decide
  have q5 : N (rep (some (2, 0) : Sg)) (some (3, 0) : Sg) = 14 := by decide
  have q6 : N (rep (some (2, 1) : Sg)) (some (3, 0) : Sg) = 0 := by decide
  have q7 : N (rep (some (3, 0) : Sg)) (some (3, 0) : Sg) = 17 := by decide
  have q8 : N (rep (some (3, 1) : Sg)) (some (3, 0) : Sg) = 0 := by decide
  have q9 : N (rep (some (4, 0) : Sg)) (some (3, 0) : Sg) = 16 := by decide
  have q10 : N (rep (some (4, 1) : Sg)) (some (3, 0) : Sg) = 0 := by decide
  rw [C_succ, Fintype.sum_option]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_two, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10]
  ring

theorem P_3_1 (n : ℕ) : C (n + 1) (some (3, 1) : Sg) = 27 * C n (some (0, 0) : Sg) + 12 * C n (some (0, 1) : Sg) + 24 * C n (some (1, 0) : Sg) + 14 * C n (some (1, 1) : Sg) + 21 * C n (some (2, 0) : Sg) + 14 * C n (some (2, 1) : Sg) + 16 * C n (some (3, 0) : Sg) + 17 * C n (some (3, 1) : Sg) + 19 * C n (some (4, 0) : Sg) + 16 * C n (some (4, 1) : Sg) := by
  have q0 : N (rep none) (some (3, 1) : Sg) = 0 := by decide
  have q1 : N (rep (some (0, 0) : Sg)) (some (3, 1) : Sg) = 27 := by decide
  have q2 : N (rep (some (0, 1) : Sg)) (some (3, 1) : Sg) = 12 := by decide
  have q3 : N (rep (some (1, 0) : Sg)) (some (3, 1) : Sg) = 24 := by decide
  have q4 : N (rep (some (1, 1) : Sg)) (some (3, 1) : Sg) = 14 := by decide
  have q5 : N (rep (some (2, 0) : Sg)) (some (3, 1) : Sg) = 21 := by decide
  have q6 : N (rep (some (2, 1) : Sg)) (some (3, 1) : Sg) = 14 := by decide
  have q7 : N (rep (some (3, 0) : Sg)) (some (3, 1) : Sg) = 16 := by decide
  have q8 : N (rep (some (3, 1) : Sg)) (some (3, 1) : Sg) = 17 := by decide
  have q9 : N (rep (some (4, 0) : Sg)) (some (3, 1) : Sg) = 19 := by decide
  have q10 : N (rep (some (4, 1) : Sg)) (some (3, 1) : Sg) = 16 := by decide
  rw [C_succ, Fintype.sum_option]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_two, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10]
  ring

theorem P_4_0 (n : ℕ) : C (n + 1) (some (4, 0) : Sg) = 24 * C n (some (0, 0) : Sg) + 28 * C n (some (1, 0) : Sg) + 28 * C n (some (2, 0) : Sg) + 34 * C n (some (3, 0) : Sg) + 32 * C n (some (4, 0) : Sg) := by
  have q0 : N (rep none) (some (4, 0) : Sg) = 0 := by decide
  have q1 : N (rep (some (0, 0) : Sg)) (some (4, 0) : Sg) = 24 := by decide
  have q2 : N (rep (some (0, 1) : Sg)) (some (4, 0) : Sg) = 0 := by decide
  have q3 : N (rep (some (1, 0) : Sg)) (some (4, 0) : Sg) = 28 := by decide
  have q4 : N (rep (some (1, 1) : Sg)) (some (4, 0) : Sg) = 0 := by decide
  have q5 : N (rep (some (2, 0) : Sg)) (some (4, 0) : Sg) = 28 := by decide
  have q6 : N (rep (some (2, 1) : Sg)) (some (4, 0) : Sg) = 0 := by decide
  have q7 : N (rep (some (3, 0) : Sg)) (some (4, 0) : Sg) = 34 := by decide
  have q8 : N (rep (some (3, 1) : Sg)) (some (4, 0) : Sg) = 0 := by decide
  have q9 : N (rep (some (4, 0) : Sg)) (some (4, 0) : Sg) = 32 := by decide
  have q10 : N (rep (some (4, 1) : Sg)) (some (4, 0) : Sg) = 0 := by decide
  rw [C_succ, Fintype.sum_option]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_two, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10]
  ring

theorem P_4_1 (n : ℕ) : C (n + 1) (some (4, 1) : Sg) = 54 * C n (some (0, 0) : Sg) + 24 * C n (some (0, 1) : Sg) + 48 * C n (some (1, 0) : Sg) + 28 * C n (some (1, 1) : Sg) + 42 * C n (some (2, 0) : Sg) + 28 * C n (some (2, 1) : Sg) + 32 * C n (some (3, 0) : Sg) + 34 * C n (some (3, 1) : Sg) + 38 * C n (some (4, 0) : Sg) + 32 * C n (some (4, 1) : Sg) := by
  have q0 : N (rep none) (some (4, 1) : Sg) = 0 := by decide
  have q1 : N (rep (some (0, 0) : Sg)) (some (4, 1) : Sg) = 54 := by decide
  have q2 : N (rep (some (0, 1) : Sg)) (some (4, 1) : Sg) = 24 := by decide
  have q3 : N (rep (some (1, 0) : Sg)) (some (4, 1) : Sg) = 48 := by decide
  have q4 : N (rep (some (1, 1) : Sg)) (some (4, 1) : Sg) = 28 := by decide
  have q5 : N (rep (some (2, 0) : Sg)) (some (4, 1) : Sg) = 42 := by decide
  have q6 : N (rep (some (2, 1) : Sg)) (some (4, 1) : Sg) = 28 := by decide
  have q7 : N (rep (some (3, 0) : Sg)) (some (4, 1) : Sg) = 32 := by decide
  have q8 : N (rep (some (3, 1) : Sg)) (some (4, 1) : Sg) = 34 := by decide
  have q9 : N (rep (some (4, 0) : Sg)) (some (4, 1) : Sg) = 38 := by decide
  have q10 : N (rep (some (4, 1) : Sg)) (some (4, 1) : Sg) = 32 := by decide
  rw [C_succ, Fintype.sum_option]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_two, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10]
  ring

theorem V0 :
    C 0 (some (0, 0) : Sg) = 0 ∧
    C 0 (some (0, 1) : Sg) = 0 ∧
    C 0 (some (1, 0) : Sg) = 0 ∧
    C 0 (some (1, 1) : Sg) = 36 ∧
    C 0 (some (2, 0) : Sg) = 0 ∧
    C 0 (some (2, 1) : Sg) = 36 ∧
    C 0 (some (3, 0) : Sg) = 36 ∧
    C 0 (some (3, 1) : Sg) = 12 ∧
    C 0 (some (4, 0) : Sg) = 72 ∧
    C 0 (some (4, 1) : Sg) = 24 := by
  have c0 : C 0 (some (0, 0) : Sg) = 0 := by rw [C0]; decide
  have c1 : C 0 (some (0, 1) : Sg) = 0 := by rw [C0]; decide
  have c2 : C 0 (some (1, 0) : Sg) = 0 := by rw [C0]; decide
  have c3 : C 0 (some (1, 1) : Sg) = 36 := by rw [C0]; decide
  have c4 : C 0 (some (2, 0) : Sg) = 0 := by rw [C0]; decide
  have c5 : C 0 (some (2, 1) : Sg) = 36 := by rw [C0]; decide
  have c6 : C 0 (some (3, 0) : Sg) = 36 := by rw [C0]; decide
  have c7 : C 0 (some (3, 1) : Sg) = 12 := by rw [C0]; decide
  have c8 : C 0 (some (4, 0) : Sg) = 72 := by rw [C0]; decide
  have c9 : C 0 (some (4, 1) : Sg) = 24 := by rw [C0]; decide
  exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩

theorem V1 :
    C 1 (some (0, 0) : Sg) = 0 ∧
    C 1 (some (0, 1) : Sg) = 0 ∧
    C 1 (some (1, 0) : Sg) = 0 ∧
    C 1 (some (1, 1) : Sg) = 1512 ∧
    C 1 (some (2, 0) : Sg) = 0 ∧
    C 1 (some (2, 1) : Sg) = 1764 ∧
    C 1 (some (3, 0) : Sg) = 1764 ∧
    C 1 (some (3, 1) : Sg) = 3540 ∧
    C 1 (some (4, 0) : Sg) = 3528 ∧
    C 1 (some (4, 1) : Sg) = 7080 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := V0
  simp only [P_0_0 0, P_0_1 0, P_1_0 0, P_1_1 0, P_2_0 0, P_2_1 0, P_3_0 0, P_3_1 0, P_4_0 0, P_4_1 0, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  decide

theorem Hf (m : ℕ) :
    (C (m + 1) (some (0, 0) : Sg) : ℚ) = 0 ∧
    (C (m + 1) (some (0, 1) : Sg) : ℚ) = 0 ∧
    (C (m + 1) (some (1, 0) : Sg) : ℚ) = 0 ∧
    (C (m + 1) (some (1, 1) : Sg) : ℚ) = (1512 : ℚ) * (49 : ℚ) ^ m ∧
    (C (m + 1) (some (2, 0) : Sg) : ℚ) = 0 ∧
    (C (m + 1) (some (2, 1) : Sg) : ℚ) = (1764 : ℚ) * (49 : ℚ) ^ m ∧
    (C (m + 1) (some (3, 0) : Sg) : ℚ) = (1764 : ℚ) * (49 : ℚ) ^ m ∧
    (C (m + 1) (some (3, 1) : Sg) : ℚ) = (3540 : ℚ) * (49 : ℚ) ^ m + (2880 : ℚ) * ((m : ℕ) : ℚ) ^ 1 * (49 : ℚ) ^ m ∧
    (C (m + 1) (some (4, 0) : Sg) : ℚ) = (3528 : ℚ) * (49 : ℚ) ^ m ∧
    (C (m + 1) (some (4, 1) : Sg) : ℚ) = (7080 : ℚ) * (49 : ℚ) ^ m + (5760 : ℚ) * ((m : ℕ) : ℚ) ^ 1 * (49 : ℚ) ^ m := by
  induction m with
  | zero =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := V1
    simp only [Nat.zero_add, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    norm_num
  | succ m ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih
    simp only [P_0_0 (m + 1), P_0_1 (m + 1), P_1_0 (m + 1), P_1_1 (m + 1), P_2_0 (m + 1), P_2_1 (m + 1), P_3_0 (m + 1), P_3_1 (m + 1), P_4_0 (m + 1), P_4_1 (m + 1)]
    push_cast
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring

def acc : Sg → Prop
  | none => False
  | some (_, e) => e = 1

instance : DecidablePred acc := fun s => by
  cases s with
  | none => exact isFalse id
  | some t => exact inferInstanceAs (Decidable (t.2 = 1))

theorem acc_phi {n : ℕ} (x : Fin (n + 1) → Row) : acc (pi (phi x)) ↔ pairsTotallingThree n x = 1 := by
  unfold phi mk
  split_ifs with h
  · simp only [pi, acc, Fin.ext_iff, Fin.val_one]
  · simp only [pi, acc, false_iff]
    omega

theorem a_expl (n : ℕ) : a (n + 1) = C n (some (0, 1)) + C n (some (1, 1)) + C n (some (2, 1)) +
    C n (some (3, 1)) + C n (some (4, 1)) := by
  have hs : a (n + 1) = ∑ k, if acc k then C n k else 0 := by
    rw [a]
    simp only [← acc_phi]
    rw [card_filter]
    rw [sum_pp (fun k => if acc k then 1 else 0)]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have hnone : (if acc none then C n none else 0) = 0 := if_neg id
  rw [hs, Fintype.sum_option, hnone, zero_add]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_two, acc]
  norm_num

theorem aval (m : ℕ) : (a (m + 2) : ℚ) = 72 * 49 ^ m * (120 * ((m : ℚ) + 2) - 47) := by
  obtain ⟨-, h1, -, h3, -, h5, -, h7, -, h9⟩ := Hf m
  rw [a_expl]
  push_cast
  rw [h1, h3, h5, h7, h9]
  ring

theorem a0 : a 0 = 0 := rfl

theorem a1 : a 1 = 108 := by
  obtain ⟨-, h1, -, h3, -, h5, -, h7, -, h9⟩ := V0
  rw [a_expl, h1, h3, h5, h7, h9]

theorem a2 : (a 2 : ℚ) = 13896 := by
  rw [aval 0]; norm_num

theorem a3 : (a 3 : ℚ) = 1104264 := by
  rw [aval 1]; norm_num

end A269272P

open A269272P in
theorem OMA.solution : type_of% @OMA.S_oeis_a269272.main := by
  refine ⟨fun n hn => ?_, ?_, fun n hn => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [show m + 4 - 1 = m + 1 + 2 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 = m + 2 + 2 by omega]
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [aval, aval, aval]
    push_cast
    ring
  · open PowerSeries in
    have hq : ∀ F : PowerSeries ℚ, F * (1 - 49 * X) ^ 2 =
        F - C (98 : ℚ) * (F * X ^ 1) + C (2401 : ℚ) * (F * X ^ 2) := by
      intro F; simp only [map_ofNat]; ring
    have hr : (36 * X * (3 + 92 * X + 49 * X ^ 2) : PowerSeries ℚ) =
        X ^ 1 * C (108 : ℚ) + X ^ 2 * C (3312 : ℚ) + X ^ 3 * C (1764 : ℚ) := by
      simp only [map_ofNat]; ring
    rw [hq, hr]
    ext n
    simp only [map_add, map_sub, coeff_mul_X_pow', coeff_C_mul, coeff_mk, coeff_mul_C, coeff_X_pow]
    by_cases hn : n < 4
    · interval_cases n
      · norm_num only [a0]
        simp only [↓reduceIte]
        norm_num
      · norm_num only [a0, a1]
        simp only [↓reduceIte]
        norm_num
      · norm_num only [a0, a1, a2]
        simp only [↓reduceIte]
        norm_num
      · norm_num only [a1, a2, a3]
        simp only [↓reduceIte]
        norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      simp only [show m + 4 - 1 = m + 1 + 2 by omega, show m + 4 - 2 = m + 2 by omega,
        show 1 ≤ m + 4 by omega, show 2 ≤ m + 4 by omega, if_true,
        show m + 4 ≠ 1 by omega, show m + 4 ≠ 2 by omega, show m + 4 ≠ 3 by omega, if_false]
      rw [show m + 4 = m + 2 + 2 by omega, aval, aval, aval]
      push_cast
      ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [aval]
    push_cast
    rw [add_sub_cancel_right, zpow_natCast]
