import OMAStatements.S_oeis_a229472
import Mathlib

open Finset

namespace A229472P
open OMA.S_oeis_a229472

def R {n : ℕ} (f : Fin n → Fin 4) : Prop := ∀ i : Fin n, ∀ u < f i, ∃ i' < i, f i' = u

instance {n : ℕ} : DecidablePred (@R n) := fun f => by unfold R; infer_instance

def M {n : ℕ} (f : Fin n → Fin 4) : ℕ :=
  (univ.filter (fun p : Fin n × Fin n => p.2.val = p.1.val + 1 ∧ f p.1 = f p.2)).card

def img {n : ℕ} (f : Fin n → Fin 4) : Finset (Fin 4) := univ.filter (fun u => ∃ i, f i = u)

def lst {n : ℕ} (f : Fin n → Fin 4) : Fin 4 := if h : 0 < n then f ⟨n - 1, by omega⟩ else 0

theorem lst_snoc {n : ℕ} (f : Fin n → Fin 4) (c : Fin 4) :
    lst (Fin.snoc f c : Fin (n + 1) → Fin 4) = c := by
  have : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp
  rw [lst, dif_pos (by omega), this, Fin.snoc_last]

theorem img_snoc {n : ℕ} (f : Fin n → Fin 4) (c : Fin 4) :
    img (Fin.snoc f c : Fin (n + 1) → Fin 4) = insert c (img f) := by
  ext u; simp [img, Fin.exists_fin_succ', eq_comm, or_comm]

theorem R_snoc {n : ℕ} (f : Fin n → Fin 4) (c : Fin 4) :
    R (Fin.snoc f c : Fin (n + 1) → Fin 4) ↔ R f ∧ ∀ u < c, ∃ i, f i = u := by
  have hl : ∀ i : Fin n, ¬ Fin.last n < i.castSucc := fun i => not_lt.2 (Fin.castSucc_lt_last i).le
  have e1 : ∀ (i : Fin n) (u : Fin 4), (∃ i' < i.castSucc, (Fin.snoc f c : Fin (n + 1) → Fin 4) i' = u) ↔
      ∃ i' < i, f i' = u := by
    intro i u
    rw [Fin.exists_fin_succ']
    simp only [Fin.castSucc_lt_castSucc_iff, Fin.snoc_castSucc, Fin.snoc_last, hl, false_and, or_false]
  have e2 : ∀ u : Fin 4, (∃ i' < Fin.last n, (Fin.snoc f c : Fin (n + 1) → Fin 4) i' = u) ↔
      ∃ i, f i = u := by
    intro u
    rw [Fin.exists_fin_succ']
    simp only [Fin.castSucc_lt_last, Fin.snoc_castSucc, true_and, lt_self_iff_false, false_and, or_false]
  unfold R
  rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, e1, e2]

theorem M_snoc {n : ℕ} (f : Fin n → Fin 4) (c : Fin 4) :
    M (Fin.snoc f c : Fin (n + 1) → Fin 4) = M f + if 0 < n ∧ lst f = c then 1 else 0 := by
  simp only [M, card_filter, Fintype.sum_prod_type, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  have z : ∀ x : Fin n, ¬ (x.val = n + 1 ∧ c = f x) := fun x h => by omega
  have z2 : ¬ (n = n + 1 ∧ True) := fun h => by omega
  simp only [z, z2, if_false, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib]
  congr 1
  cases n with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc]
    have z3 : ∀ x : Fin m, ¬ (m + 1 = (x.castSucc : Fin (m + 1)).val + 1 ∧ f x.castSucc = c) :=
      fun x h => by simp at h; omega
    have e : lst f = f (Fin.last m) := by
      rw [lst, dif_pos (by omega)]; rfl
    simp only [z3, if_false, Finset.sum_const_zero, zero_add, Fin.val_last, e, true_and,
      Nat.succ_pos]

theorem img_R {n : ℕ} (f : Fin n → Fin 4) (h : R f) : ∀ u, u ∈ img f ↔ u.val < (img f).card := by
  have key : ∀ S : Finset (Fin 4), (∀ u ∈ S, ∀ v < u, v ∈ S) → ∀ u, u ∈ S ↔ u.val < S.card := by
    decide
  apply key
  intro u hu v hv
  simp only [img, mem_filter, mem_univ, true_and] at hu ⊢
  obtain ⟨i, rfl⟩ := hu
  obtain ⟨i', -, h'⟩ := h i v hv
  exact ⟨i', h'⟩

abbrev St := Option (Fin 5 × Fin 4 × Fin 2)

def mk (k l e : ℕ) : St :=
  if h : k < 5 ∧ l < 4 ∧ e < 2 then some (⟨k, h.1⟩, ⟨l, h.2.1⟩, ⟨e, h.2.2⟩) else none

def st {n : ℕ} (f : Fin n → Fin 4) : St := if R f then mk (img f).card (lst f).val (M f) else none

def step : St → Fin 4 → St
  | none, _ => none
  | some (k, l, e), c =>
    if c.val ≤ k.val then
      mk (if c.val < k.val then k.val else k.val + 1) c.val (e.val + if 0 < k.val ∧ l = c then 1 else 0)
    else none

theorem le_iff (c : Fin 4) (k : ℕ) : (∀ u < c, u.val < k) ↔ c.val ≤ k := by
  constructor
  · intro h
    by_contra h'
    have := h ⟨c.val - 1, by omega⟩ (by rw [Fin.lt_def]; simp; omega)
    simp at this; omega
  · intro h u hu
    have := Fin.lt_def.1 hu; omega

theorem card_img_pos {n : ℕ} (f : Fin n → Fin 4) : 0 < (img f).card ↔ 0 < n := by
  rw [Finset.card_pos]
  constructor
  · rintro ⟨u, hu⟩
    simp only [img, mem_filter, mem_univ, true_and] at hu
    obtain ⟨i, -⟩ := hu
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  · intro h
    exact ⟨f ⟨0, h⟩, by simp [img]⟩

theorem st_snoc {n : ℕ} (f : Fin n → Fin 4) (c : Fin 4) :
    st (Fin.snoc f c : Fin (n + 1) → Fin 4) = step (st f) c := by
  unfold st
  simp only [R_snoc, img_snoc, lst_snoc, M_snoc]
  by_cases hR : R f
  · have hI := img_R f hR
    have hk : (img f).card ≤ 4 := card_le_univ _ |>.trans (by simp)
    have hc : (∀ u < c, ∃ i, f i = u) ↔ c.val ≤ (img f).card := by
      rw [← le_iff]
      refine forall_congr' fun u => imp_congr_right fun _ => ?_
      rw [← hI u]; simp [img]
    have hp := card_img_pos f
    rw [if_pos hR]
    by_cases hM : M f ≤ 1
    · have hs : mk (img f).card (lst f).val (M f) =
          some (⟨(img f).card, by omega⟩, lst f, ⟨M f, by omega⟩) := by
        rw [mk, dif_pos ⟨by omega, (lst f).isLt, by omega⟩]
      rw [hs]
      simp only [step]
      by_cases hcc : c.val ≤ (img f).card
      · rw [if_pos ⟨hR, hc.2 hcc⟩, if_pos hcc]
        have hci : c ∈ img f ↔ c.val < (img f).card := hI c
        have e1 : (insert c (img f)).card = if c.val < (img f).card then (img f).card
            else (img f).card + 1 := by
          split_ifs with h
          · rw [Finset.insert_eq_of_mem (hci.2 h)]
          · rw [Finset.card_insert_of_notMem (fun h' => h (hci.1 h'))]
        rw [e1]
        simp only [hp]
      · rw [if_neg (fun h => hcc (hc.1 h.2)), if_neg hcc]
    · have hn : mk (img f).card (lst f).val (M f) = none := by
        rw [mk, dif_neg (by omega)]
      rw [hn]
      simp only [step]
      split_ifs <;> first | rfl | (rw [mk, dif_neg (by omega)])
  · rw [if_neg (fun h => hR h.1), if_neg hR]
    rfl

def cnt (n : ℕ) (s : St) : ℕ := (univ.filter (fun f : Fin n → Fin 4 => st f = s)).card

theorem sum_st {n : ℕ} (F : St → ℕ) :
    ∑ f : Fin n → Fin 4, F (st f) = ∑ s, cnt n s * F s := by
  rw [← Finset.sum_fiberwise univ st]
  refine sum_congr rfl fun s _ => ?_
  rw [cnt, ← smul_eq_mul, ← Finset.sum_const]
  exact sum_congr rfl fun f hf => by rw [(mem_filter.1 hf).2]

theorem cnt_succ (n : ℕ) (s' : St) :
    cnt (n + 1) s' = ∑ s, (univ.filter fun c : Fin 4 => step s c = s').card * cnt n s := by
  rw [cnt, card_filter, ← (Fin.snocEquiv (fun _ => Fin 4)).sum_comp, Fintype.sum_prod_type]
  have e : ∀ (x : Fin 4) (y : Fin n → Fin 4), (Fin.snocEquiv (fun _ => Fin 4)) (x, y) = Fin.snoc y x :=
    fun _ _ => rfl
  simp only [e, st_snoc]
  have h2 : ∀ c : Fin 4, ∑ g : Fin n → Fin 4, (if step (st g) c = s' then 1 else 0) =
      ∑ s, cnt n s * if step s c = s' then 1 else 0 :=
    fun c => sum_st (fun s => if step s c = s' then 1 else 0)
  simp only [h2]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [card_filter, Finset.sum_mul]
  refine sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

theorem list_sum_count (g : St → ℕ) (L : List St) :
    (L.map g).sum = ∑ s, L.count s * g s := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons, ih, add_mul, Finset.sum_add_distrib,
      beq_iff_eq, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (mem_univ _), add_comm]

theorem cnt_list (n : ℕ) (s' : St) (L : List St)
    (hL : ∀ s, (univ.filter fun c : Fin 4 => step s c = s').card = L.count s) :
    cnt (n + 1) s' = (L.map (cnt n)).sum := by
  rw [cnt_succ, list_sum_count]
  simp only [hL]

theorem cnt0 (s : St) : cnt 0 s = if s = some (0, 0, 0) then 1 else 0 := by
  have h : ∀ f : Fin 0 → Fin 4, st f = some (0, 0, 0) := by
    intro f
    have hR : R f := fun i => i.elim0
    have hi : img f = ∅ := by ext u; simp [img]
    have hM : M f = 0 := by simp [M]
    have hl : lst f = 0 := by simp [lst]
    rw [st, if_pos hR, hi, hM, hl]
    rfl
  rw [cnt]
  split_ifs with hs
  · subst hs; simp [h]
  · simp [h, Ne.symm hs]

theorem hRM {n : ℕ} (x : Fin n → Fin 1 → Fin 4) : RowMajorNew x ↔ R (fun i => x i 0) := by
  unfold RowMajorNew R
  simp [Fin.forall_fin_one, Fin.exists_fin_one]

theorem hMM {n : ℕ} (x : Fin n → Fin 1 → Fin 4) : mistakes x = M (fun i => x i 0) := by
  unfold mistakes M
  refine Finset.card_nbij' (fun pq => (pq.1.1, pq.2.1)) (fun p => ((p.1, 0), (p.2, 0))) ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, j⟩, ⟨i', j'⟩⟩ h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, Fin.fin_one_eq_zero j,
      Fin.fin_one_eq_zero j'] at h ⊢
    simp at h
    exact h
  · rintro ⟨i, i'⟩ h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at h ⊢
    simp [h]
  · rintro ⟨⟨i, j⟩, ⟨i', j'⟩⟩ _
    simp [Fin.fin_one_eq_zero j, Fin.fin_one_eq_zero j']
  · rintro ⟨i, i'⟩ _
    rfl

theorem bridge (n : ℕ) : a n = (univ.filter (fun f : Fin n → Fin 4 => M f = 1 ∧ R f)).card := by
  unfold a
  refine Finset.card_nbij' (fun x i => x i 0) (fun f i _ => f i) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hx ⊢
    rw [← hMM, ← hRM]; exact hx
  · intro f hf
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hf ⊢
    rw [hMM, hRM]; exact hf
  · intro x _
    funext i j
    simp [Fin.fin_one_eq_zero j]
  · intro f _
    rfl

def acc : St → Prop
  | none => False
  | some (_, _, e) => e = 1

instance : DecidablePred acc := fun s => by
  cases s with
  | none => exact isFalse id
  | some t => exact inferInstanceAs (Decidable (t.2.2 = 1))

theorem acc_st {n : ℕ} (f : Fin n → Fin 4) : acc (st f) ↔ M f = 1 ∧ R f := by
  have hk : (img f).card ≤ 4 := card_le_univ _ |>.trans (by simp)
  unfold st
  by_cases hR : R f
  · rw [if_pos hR]
    by_cases hM : M f ≤ 1
    · rw [mk, dif_pos ⟨by omega, (lst f).isLt, by omega⟩]
      simp only [acc, Fin.ext_iff, Fin.val_one, hR, and_true]
    · rw [mk, dif_neg (by omega)]
      simp only [acc, false_iff]
      omega
  · rw [if_neg hR]
    simp [acc, hR]

theorem a_sum (n : ℕ) : a n = ∑ s, if acc s then cnt n s else 0 := by
  rw [bridge]
  simp only [← acc_st]
  rw [card_filter]
  have := sum_st (n := n) (fun s => if acc s then 1 else 0)
  rw [this]
  refine sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

theorem P_0_0_0 (n : ℕ) : cnt (n + 1) (some (0, 0, 0) : St) = (List.map (cnt n) []).sum :=
  cnt_list n _ _ (by decide)

theorem P_0_0_1 (n : ℕ) : cnt (n + 1) (some (0, 0, 1) : St) = (List.map (cnt n) []).sum :=
  cnt_list n _ _ (by decide)

theorem P_0_1_0 (n : ℕ) : cnt (n + 1) (some (0, 1, 0) : St) = (List.map (cnt n) []).sum :=
  cnt_list n _ _ (by decide)

theorem P_0_1_1 (n : ℕ) : cnt (n + 1) (some (0, 1, 1) : St) = (List.map (cnt n) []).sum :=
  cnt_list n _ _ (by decide)

theorem P_0_2_0 (n : ℕ) : cnt (n + 1) (some (0, 2, 0) : St) = (List.map (cnt n) []).sum :=
  cnt_list n _ _ (by decide)

theorem P_0_2_1 (n : ℕ) : cnt (n + 1) (some (0, 2, 1) : St) = (List.map (cnt n) []).sum :=
  cnt_list n _ _ (by decide)

theorem P_0_3_0 (n : ℕ) : cnt (n + 1) (some (0, 3, 0) : St) = (List.map (cnt n) []).sum :=
  cnt_list n _ _ (by decide)

theorem P_0_3_1 (n : ℕ) : cnt (n + 1) (some (0, 3, 1) : St) = (List.map (cnt n) []).sum :=
  cnt_list n _ _ (by decide)

theorem P_1_0_0 (n : ℕ) : cnt (n + 1) (some (1, 0, 0) : St) = (List.map (cnt n) [(some (0, 0, 0) : St), (some (0, 1, 0) : St), (some (0, 2, 0) : St), (some (0, 3, 0) : St), (some (1, 1, 0) : St), (some (1, 2, 0) : St), (some (1, 3, 0) : St)]).sum :=
  cnt_list n _ _ (by decide)

theorem P_1_0_1 (n : ℕ) : cnt (n + 1) (some (1, 0, 1) : St) = (List.map (cnt n) [(some (0, 0, 1) : St), (some (0, 1, 1) : St), (some (0, 2, 1) : St), (some (0, 3, 1) : St), (some (1, 0, 0) : St), (some (1, 1, 1) : St), (some (1, 2, 1) : St), (some (1, 3, 1) : St)]).sum :=
  cnt_list n _ _ (by decide)

theorem P_1_1_0 (n : ℕ) : cnt (n + 1) (some (1, 1, 0) : St) = (List.map (cnt n) []).sum :=
  cnt_list n _ _ (by decide)

theorem P_1_1_1 (n : ℕ) : cnt (n + 1) (some (1, 1, 1) : St) = (List.map (cnt n) []).sum :=
  cnt_list n _ _ (by decide)

theorem P_1_2_0 (n : ℕ) : cnt (n + 1) (some (1, 2, 0) : St) = (List.map (cnt n) []).sum :=
  cnt_list n _ _ (by decide)

theorem P_1_2_1 (n : ℕ) : cnt (n + 1) (some (1, 2, 1) : St) = (List.map (cnt n) []).sum :=
  cnt_list n _ _ (by decide)

theorem P_1_3_0 (n : ℕ) : cnt (n + 1) (some (1, 3, 0) : St) = (List.map (cnt n) []).sum :=
  cnt_list n _ _ (by decide)

theorem P_1_3_1 (n : ℕ) : cnt (n + 1) (some (1, 3, 1) : St) = (List.map (cnt n) []).sum :=
  cnt_list n _ _ (by decide)

theorem P_2_0_0 (n : ℕ) : cnt (n + 1) (some (2, 0, 0) : St) = (List.map (cnt n) [(some (2, 1, 0) : St), (some (2, 2, 0) : St), (some (2, 3, 0) : St)]).sum :=
  cnt_list n _ _ (by decide)

theorem P_2_0_1 (n : ℕ) : cnt (n + 1) (some (2, 0, 1) : St) = (List.map (cnt n) [(some (2, 0, 0) : St), (some (2, 1, 1) : St), (some (2, 2, 1) : St), (some (2, 3, 1) : St)]).sum :=
  cnt_list n _ _ (by decide)

theorem P_2_1_0 (n : ℕ) : cnt (n + 1) (some (2, 1, 0) : St) = (List.map (cnt n) [(some (1, 0, 0) : St), (some (1, 2, 0) : St), (some (1, 3, 0) : St), (some (2, 0, 0) : St), (some (2, 2, 0) : St), (some (2, 3, 0) : St)]).sum :=
  cnt_list n _ _ (by decide)

theorem P_2_1_1 (n : ℕ) : cnt (n + 1) (some (2, 1, 1) : St) = (List.map (cnt n) [(some (1, 0, 1) : St), (some (1, 1, 0) : St), (some (1, 2, 1) : St), (some (1, 3, 1) : St), (some (2, 0, 1) : St), (some (2, 1, 0) : St), (some (2, 2, 1) : St), (some (2, 3, 1) : St)]).sum :=
  cnt_list n _ _ (by decide)

theorem P_2_2_0 (n : ℕ) : cnt (n + 1) (some (2, 2, 0) : St) = (List.map (cnt n) []).sum :=
  cnt_list n _ _ (by decide)

theorem P_2_2_1 (n : ℕ) : cnt (n + 1) (some (2, 2, 1) : St) = (List.map (cnt n) []).sum :=
  cnt_list n _ _ (by decide)

theorem P_2_3_0 (n : ℕ) : cnt (n + 1) (some (2, 3, 0) : St) = (List.map (cnt n) []).sum :=
  cnt_list n _ _ (by decide)

theorem P_2_3_1 (n : ℕ) : cnt (n + 1) (some (2, 3, 1) : St) = (List.map (cnt n) []).sum :=
  cnt_list n _ _ (by decide)

theorem P_3_0_0 (n : ℕ) : cnt (n + 1) (some (3, 0, 0) : St) = (List.map (cnt n) [(some (3, 1, 0) : St), (some (3, 2, 0) : St), (some (3, 3, 0) : St)]).sum :=
  cnt_list n _ _ (by decide)

theorem P_3_0_1 (n : ℕ) : cnt (n + 1) (some (3, 0, 1) : St) = (List.map (cnt n) [(some (3, 0, 0) : St), (some (3, 1, 1) : St), (some (3, 2, 1) : St), (some (3, 3, 1) : St)]).sum :=
  cnt_list n _ _ (by decide)

theorem P_3_1_0 (n : ℕ) : cnt (n + 1) (some (3, 1, 0) : St) = (List.map (cnt n) [(some (3, 0, 0) : St), (some (3, 2, 0) : St), (some (3, 3, 0) : St)]).sum :=
  cnt_list n _ _ (by decide)

theorem P_3_1_1 (n : ℕ) : cnt (n + 1) (some (3, 1, 1) : St) = (List.map (cnt n) [(some (3, 0, 1) : St), (some (3, 1, 0) : St), (some (3, 2, 1) : St), (some (3, 3, 1) : St)]).sum :=
  cnt_list n _ _ (by decide)

theorem P_3_2_0 (n : ℕ) : cnt (n + 1) (some (3, 2, 0) : St) = (List.map (cnt n) [(some (2, 0, 0) : St), (some (2, 1, 0) : St), (some (2, 3, 0) : St), (some (3, 0, 0) : St), (some (3, 1, 0) : St), (some (3, 3, 0) : St)]).sum :=
  cnt_list n _ _ (by decide)

theorem P_3_2_1 (n : ℕ) : cnt (n + 1) (some (3, 2, 1) : St) = (List.map (cnt n) [(some (2, 0, 1) : St), (some (2, 1, 1) : St), (some (2, 2, 0) : St), (some (2, 3, 1) : St), (some (3, 0, 1) : St), (some (3, 1, 1) : St), (some (3, 2, 0) : St), (some (3, 3, 1) : St)]).sum :=
  cnt_list n _ _ (by decide)

theorem P_3_3_0 (n : ℕ) : cnt (n + 1) (some (3, 3, 0) : St) = (List.map (cnt n) []).sum :=
  cnt_list n _ _ (by decide)

theorem P_3_3_1 (n : ℕ) : cnt (n + 1) (some (3, 3, 1) : St) = (List.map (cnt n) []).sum :=
  cnt_list n _ _ (by decide)

theorem P_4_0_0 (n : ℕ) : cnt (n + 1) (some (4, 0, 0) : St) = (List.map (cnt n) [(some (4, 1, 0) : St), (some (4, 2, 0) : St), (some (4, 3, 0) : St)]).sum :=
  cnt_list n _ _ (by decide)

theorem P_4_0_1 (n : ℕ) : cnt (n + 1) (some (4, 0, 1) : St) = (List.map (cnt n) [(some (4, 0, 0) : St), (some (4, 1, 1) : St), (some (4, 2, 1) : St), (some (4, 3, 1) : St)]).sum :=
  cnt_list n _ _ (by decide)

theorem P_4_1_0 (n : ℕ) : cnt (n + 1) (some (4, 1, 0) : St) = (List.map (cnt n) [(some (4, 0, 0) : St), (some (4, 2, 0) : St), (some (4, 3, 0) : St)]).sum :=
  cnt_list n _ _ (by decide)

theorem P_4_1_1 (n : ℕ) : cnt (n + 1) (some (4, 1, 1) : St) = (List.map (cnt n) [(some (4, 0, 1) : St), (some (4, 1, 0) : St), (some (4, 2, 1) : St), (some (4, 3, 1) : St)]).sum :=
  cnt_list n _ _ (by decide)

theorem P_4_2_0 (n : ℕ) : cnt (n + 1) (some (4, 2, 0) : St) = (List.map (cnt n) [(some (4, 0, 0) : St), (some (4, 1, 0) : St), (some (4, 3, 0) : St)]).sum :=
  cnt_list n _ _ (by decide)

theorem P_4_2_1 (n : ℕ) : cnt (n + 1) (some (4, 2, 1) : St) = (List.map (cnt n) [(some (4, 0, 1) : St), (some (4, 1, 1) : St), (some (4, 2, 0) : St), (some (4, 3, 1) : St)]).sum :=
  cnt_list n _ _ (by decide)

theorem P_4_3_0 (n : ℕ) : cnt (n + 1) (some (4, 3, 0) : St) = (List.map (cnt n) [(some (3, 0, 0) : St), (some (3, 1, 0) : St), (some (3, 2, 0) : St), (some (4, 0, 0) : St), (some (4, 1, 0) : St), (some (4, 2, 0) : St)]).sum :=
  cnt_list n _ _ (by decide)

theorem P_4_3_1 (n : ℕ) : cnt (n + 1) (some (4, 3, 1) : St) = (List.map (cnt n) [(some (3, 0, 1) : St), (some (3, 1, 1) : St), (some (3, 2, 1) : St), (some (3, 3, 0) : St), (some (4, 0, 1) : St), (some (4, 1, 1) : St), (some (4, 2, 1) : St), (some (4, 3, 0) : St)]).sum :=
  cnt_list n _ _ (by decide)

theorem V0 :
    cnt 0 (some (0, 0, 0) : St) = 1 ∧
    cnt 0 (some (0, 0, 1) : St) = 0 ∧
    cnt 0 (some (0, 1, 0) : St) = 0 ∧
    cnt 0 (some (0, 1, 1) : St) = 0 ∧
    cnt 0 (some (0, 2, 0) : St) = 0 ∧
    cnt 0 (some (0, 2, 1) : St) = 0 ∧
    cnt 0 (some (0, 3, 0) : St) = 0 ∧
    cnt 0 (some (0, 3, 1) : St) = 0 ∧
    cnt 0 (some (1, 0, 0) : St) = 0 ∧
    cnt 0 (some (1, 0, 1) : St) = 0 ∧
    cnt 0 (some (1, 1, 0) : St) = 0 ∧
    cnt 0 (some (1, 1, 1) : St) = 0 ∧
    cnt 0 (some (1, 2, 0) : St) = 0 ∧
    cnt 0 (some (1, 2, 1) : St) = 0 ∧
    cnt 0 (some (1, 3, 0) : St) = 0 ∧
    cnt 0 (some (1, 3, 1) : St) = 0 ∧
    cnt 0 (some (2, 0, 0) : St) = 0 ∧
    cnt 0 (some (2, 0, 1) : St) = 0 ∧
    cnt 0 (some (2, 1, 0) : St) = 0 ∧
    cnt 0 (some (2, 1, 1) : St) = 0 ∧
    cnt 0 (some (2, 2, 0) : St) = 0 ∧
    cnt 0 (some (2, 2, 1) : St) = 0 ∧
    cnt 0 (some (2, 3, 0) : St) = 0 ∧
    cnt 0 (some (2, 3, 1) : St) = 0 ∧
    cnt 0 (some (3, 0, 0) : St) = 0 ∧
    cnt 0 (some (3, 0, 1) : St) = 0 ∧
    cnt 0 (some (3, 1, 0) : St) = 0 ∧
    cnt 0 (some (3, 1, 1) : St) = 0 ∧
    cnt 0 (some (3, 2, 0) : St) = 0 ∧
    cnt 0 (some (3, 2, 1) : St) = 0 ∧
    cnt 0 (some (3, 3, 0) : St) = 0 ∧
    cnt 0 (some (3, 3, 1) : St) = 0 ∧
    cnt 0 (some (4, 0, 0) : St) = 0 ∧
    cnt 0 (some (4, 0, 1) : St) = 0 ∧
    cnt 0 (some (4, 1, 0) : St) = 0 ∧
    cnt 0 (some (4, 1, 1) : St) = 0 ∧
    cnt 0 (some (4, 2, 0) : St) = 0 ∧
    cnt 0 (some (4, 2, 1) : St) = 0 ∧
    cnt 0 (some (4, 3, 0) : St) = 0 ∧
    cnt 0 (some (4, 3, 1) : St) = 0 := by
  simp only [cnt0]
  decide

theorem V1 :
    cnt 1 (some (0, 0, 0) : St) = 0 ∧
    cnt 1 (some (0, 0, 1) : St) = 0 ∧
    cnt 1 (some (0, 1, 0) : St) = 0 ∧
    cnt 1 (some (0, 1, 1) : St) = 0 ∧
    cnt 1 (some (0, 2, 0) : St) = 0 ∧
    cnt 1 (some (0, 2, 1) : St) = 0 ∧
    cnt 1 (some (0, 3, 0) : St) = 0 ∧
    cnt 1 (some (0, 3, 1) : St) = 0 ∧
    cnt 1 (some (1, 0, 0) : St) = 1 ∧
    cnt 1 (some (1, 0, 1) : St) = 0 ∧
    cnt 1 (some (1, 1, 0) : St) = 0 ∧
    cnt 1 (some (1, 1, 1) : St) = 0 ∧
    cnt 1 (some (1, 2, 0) : St) = 0 ∧
    cnt 1 (some (1, 2, 1) : St) = 0 ∧
    cnt 1 (some (1, 3, 0) : St) = 0 ∧
    cnt 1 (some (1, 3, 1) : St) = 0 ∧
    cnt 1 (some (2, 0, 0) : St) = 0 ∧
    cnt 1 (some (2, 0, 1) : St) = 0 ∧
    cnt 1 (some (2, 1, 0) : St) = 0 ∧
    cnt 1 (some (2, 1, 1) : St) = 0 ∧
    cnt 1 (some (2, 2, 0) : St) = 0 ∧
    cnt 1 (some (2, 2, 1) : St) = 0 ∧
    cnt 1 (some (2, 3, 0) : St) = 0 ∧
    cnt 1 (some (2, 3, 1) : St) = 0 ∧
    cnt 1 (some (3, 0, 0) : St) = 0 ∧
    cnt 1 (some (3, 0, 1) : St) = 0 ∧
    cnt 1 (some (3, 1, 0) : St) = 0 ∧
    cnt 1 (some (3, 1, 1) : St) = 0 ∧
    cnt 1 (some (3, 2, 0) : St) = 0 ∧
    cnt 1 (some (3, 2, 1) : St) = 0 ∧
    cnt 1 (some (3, 3, 0) : St) = 0 ∧
    cnt 1 (some (3, 3, 1) : St) = 0 ∧
    cnt 1 (some (4, 0, 0) : St) = 0 ∧
    cnt 1 (some (4, 0, 1) : St) = 0 ∧
    cnt 1 (some (4, 1, 0) : St) = 0 ∧
    cnt 1 (some (4, 1, 1) : St) = 0 ∧
    cnt 1 (some (4, 2, 0) : St) = 0 ∧
    cnt 1 (some (4, 2, 1) : St) = 0 ∧
    cnt 1 (some (4, 3, 0) : St) = 0 ∧
    cnt 1 (some (4, 3, 1) : St) = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩ := V0
  simp only [P_0_0_0 0, P_0_0_1 0, P_0_1_0 0, P_0_1_1 0, P_0_2_0 0, P_0_2_1 0, P_0_3_0 0, P_0_3_1 0, P_1_0_0 0, P_1_0_1 0, P_1_1_0 0, P_1_1_1 0, P_1_2_0 0, P_1_2_1 0, P_1_3_0 0, P_1_3_1 0, P_2_0_0 0, P_2_0_1 0, P_2_1_0 0, P_2_1_1 0, P_2_2_0 0, P_2_2_1 0, P_2_3_0 0, P_2_3_1 0, P_3_0_0 0, P_3_0_1 0, P_3_1_0 0, P_3_1_1 0, P_3_2_0 0, P_3_2_1 0, P_3_3_0 0, P_3_3_1 0, P_4_0_0 0, P_4_0_1 0, P_4_1_0 0, P_4_1_1 0, P_4_2_0 0, P_4_2_1 0, P_4_3_0 0, P_4_3_1 0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39]
  decide

theorem V2 :
    cnt 2 (some (0, 0, 0) : St) = 0 ∧
    cnt 2 (some (0, 0, 1) : St) = 0 ∧
    cnt 2 (some (0, 1, 0) : St) = 0 ∧
    cnt 2 (some (0, 1, 1) : St) = 0 ∧
    cnt 2 (some (0, 2, 0) : St) = 0 ∧
    cnt 2 (some (0, 2, 1) : St) = 0 ∧
    cnt 2 (some (0, 3, 0) : St) = 0 ∧
    cnt 2 (some (0, 3, 1) : St) = 0 ∧
    cnt 2 (some (1, 0, 0) : St) = 0 ∧
    cnt 2 (some (1, 0, 1) : St) = 1 ∧
    cnt 2 (some (1, 1, 0) : St) = 0 ∧
    cnt 2 (some (1, 1, 1) : St) = 0 ∧
    cnt 2 (some (1, 2, 0) : St) = 0 ∧
    cnt 2 (some (1, 2, 1) : St) = 0 ∧
    cnt 2 (some (1, 3, 0) : St) = 0 ∧
    cnt 2 (some (1, 3, 1) : St) = 0 ∧
    cnt 2 (some (2, 0, 0) : St) = 0 ∧
    cnt 2 (some (2, 0, 1) : St) = 0 ∧
    cnt 2 (some (2, 1, 0) : St) = 1 ∧
    cnt 2 (some (2, 1, 1) : St) = 0 ∧
    cnt 2 (some (2, 2, 0) : St) = 0 ∧
    cnt 2 (some (2, 2, 1) : St) = 0 ∧
    cnt 2 (some (2, 3, 0) : St) = 0 ∧
    cnt 2 (some (2, 3, 1) : St) = 0 ∧
    cnt 2 (some (3, 0, 0) : St) = 0 ∧
    cnt 2 (some (3, 0, 1) : St) = 0 ∧
    cnt 2 (some (3, 1, 0) : St) = 0 ∧
    cnt 2 (some (3, 1, 1) : St) = 0 ∧
    cnt 2 (some (3, 2, 0) : St) = 0 ∧
    cnt 2 (some (3, 2, 1) : St) = 0 ∧
    cnt 2 (some (3, 3, 0) : St) = 0 ∧
    cnt 2 (some (3, 3, 1) : St) = 0 ∧
    cnt 2 (some (4, 0, 0) : St) = 0 ∧
    cnt 2 (some (4, 0, 1) : St) = 0 ∧
    cnt 2 (some (4, 1, 0) : St) = 0 ∧
    cnt 2 (some (4, 1, 1) : St) = 0 ∧
    cnt 2 (some (4, 2, 0) : St) = 0 ∧
    cnt 2 (some (4, 2, 1) : St) = 0 ∧
    cnt 2 (some (4, 3, 0) : St) = 0 ∧
    cnt 2 (some (4, 3, 1) : St) = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩ := V1
  simp only [P_0_0_0 1, P_0_0_1 1, P_0_1_0 1, P_0_1_1 1, P_0_2_0 1, P_0_2_1 1, P_0_3_0 1, P_0_3_1 1, P_1_0_0 1, P_1_0_1 1, P_1_1_0 1, P_1_1_1 1, P_1_2_0 1, P_1_2_1 1, P_1_3_0 1, P_1_3_1 1, P_2_0_0 1, P_2_0_1 1, P_2_1_0 1, P_2_1_1 1, P_2_2_0 1, P_2_2_1 1, P_2_3_0 1, P_2_3_1 1, P_3_0_0 1, P_3_0_1 1, P_3_1_0 1, P_3_1_1 1, P_3_2_0 1, P_3_2_1 1, P_3_3_0 1, P_3_3_1 1, P_4_0_0 1, P_4_0_1 1, P_4_1_0 1, P_4_1_1 1, P_4_2_0 1, P_4_2_1 1, P_4_3_0 1, P_4_3_1 1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39]
  decide

theorem V3 :
    cnt 3 (some (0, 0, 0) : St) = 0 ∧
    cnt 3 (some (0, 0, 1) : St) = 0 ∧
    cnt 3 (some (0, 1, 0) : St) = 0 ∧
    cnt 3 (some (0, 1, 1) : St) = 0 ∧
    cnt 3 (some (0, 2, 0) : St) = 0 ∧
    cnt 3 (some (0, 2, 1) : St) = 0 ∧
    cnt 3 (some (0, 3, 0) : St) = 0 ∧
    cnt 3 (some (0, 3, 1) : St) = 0 ∧
    cnt 3 (some (1, 0, 0) : St) = 0 ∧
    cnt 3 (some (1, 0, 1) : St) = 0 ∧
    cnt 3 (some (1, 1, 0) : St) = 0 ∧
    cnt 3 (some (1, 1, 1) : St) = 0 ∧
    cnt 3 (some (1, 2, 0) : St) = 0 ∧
    cnt 3 (some (1, 2, 1) : St) = 0 ∧
    cnt 3 (some (1, 3, 0) : St) = 0 ∧
    cnt 3 (some (1, 3, 1) : St) = 0 ∧
    cnt 3 (some (2, 0, 0) : St) = 1 ∧
    cnt 3 (some (2, 0, 1) : St) = 0 ∧
    cnt 3 (some (2, 1, 0) : St) = 0 ∧
    cnt 3 (some (2, 1, 1) : St) = 2 ∧
    cnt 3 (some (2, 2, 0) : St) = 0 ∧
    cnt 3 (some (2, 2, 1) : St) = 0 ∧
    cnt 3 (some (2, 3, 0) : St) = 0 ∧
    cnt 3 (some (2, 3, 1) : St) = 0 ∧
    cnt 3 (some (3, 0, 0) : St) = 0 ∧
    cnt 3 (some (3, 0, 1) : St) = 0 ∧
    cnt 3 (some (3, 1, 0) : St) = 0 ∧
    cnt 3 (some (3, 1, 1) : St) = 0 ∧
    cnt 3 (some (3, 2, 0) : St) = 1 ∧
    cnt 3 (some (3, 2, 1) : St) = 0 ∧
    cnt 3 (some (3, 3, 0) : St) = 0 ∧
    cnt 3 (some (3, 3, 1) : St) = 0 ∧
    cnt 3 (some (4, 0, 0) : St) = 0 ∧
    cnt 3 (some (4, 0, 1) : St) = 0 ∧
    cnt 3 (some (4, 1, 0) : St) = 0 ∧
    cnt 3 (some (4, 1, 1) : St) = 0 ∧
    cnt 3 (some (4, 2, 0) : St) = 0 ∧
    cnt 3 (some (4, 2, 1) : St) = 0 ∧
    cnt 3 (some (4, 3, 0) : St) = 0 ∧
    cnt 3 (some (4, 3, 1) : St) = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩ := V2
  simp only [P_0_0_0 2, P_0_0_1 2, P_0_1_0 2, P_0_1_1 2, P_0_2_0 2, P_0_2_1 2, P_0_3_0 2, P_0_3_1 2, P_1_0_0 2, P_1_0_1 2, P_1_1_0 2, P_1_1_1 2, P_1_2_0 2, P_1_2_1 2, P_1_3_0 2, P_1_3_1 2, P_2_0_0 2, P_2_0_1 2, P_2_1_0 2, P_2_1_1 2, P_2_2_0 2, P_2_2_1 2, P_2_3_0 2, P_2_3_1 2, P_3_0_0 2, P_3_0_1 2, P_3_1_0 2, P_3_1_1 2, P_3_2_0 2, P_3_2_1 2, P_3_3_0 2, P_3_3_1 2, P_4_0_0 2, P_4_0_1 2, P_4_1_0 2, P_4_1_1 2, P_4_2_0 2, P_4_2_1 2, P_4_3_0 2, P_4_3_1 2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39]
  decide

theorem Hf (m : ℕ) :
    (cnt (m + 3) (some (0, 0, 0) : St) : ℚ) = 0 ∧
    (cnt (m + 3) (some (0, 0, 1) : St) : ℚ) = 0 ∧
    (cnt (m + 3) (some (0, 1, 0) : St) : ℚ) = 0 ∧
    (cnt (m + 3) (some (0, 1, 1) : St) : ℚ) = 0 ∧
    (cnt (m + 3) (some (0, 2, 0) : St) : ℚ) = 0 ∧
    (cnt (m + 3) (some (0, 2, 1) : St) : ℚ) = 0 ∧
    (cnt (m + 3) (some (0, 3, 0) : St) : ℚ) = 0 ∧
    (cnt (m + 3) (some (0, 3, 1) : St) : ℚ) = 0 ∧
    (cnt (m + 3) (some (1, 0, 0) : St) : ℚ) = 0 ∧
    (cnt (m + 3) (some (1, 0, 1) : St) : ℚ) = 0 ∧
    (cnt (m + 3) (some (1, 1, 0) : St) : ℚ) = 0 ∧
    (cnt (m + 3) (some (1, 1, 1) : St) : ℚ) = 0 ∧
    (cnt (m + 3) (some (1, 2, 0) : St) : ℚ) = 0 ∧
    (cnt (m + 3) (some (1, 2, 1) : St) : ℚ) = 0 ∧
    (cnt (m + 3) (some (1, 3, 0) : St) : ℚ) = 0 ∧
    (cnt (m + 3) (some (1, 3, 1) : St) : ℚ) = 0 ∧
    (cnt (m + 3) (some (2, 0, 0) : St) : ℚ) = (1 / 2 : ℚ) + (1 / 2 : ℚ) * (-1 : ℚ) ^ m ∧
    (cnt (m + 3) (some (2, 0, 1) : St) : ℚ) = (1 : ℚ) + (1 / 2 : ℚ) * ((m : ℕ) : ℚ) ^ 1 + (-1 : ℚ) * (-1 : ℚ) ^ m + (-1 / 2 : ℚ) * ((m : ℕ) : ℚ) ^ 1 * (-1 : ℚ) ^ m ∧
    (cnt (m + 3) (some (2, 1, 0) : St) : ℚ) = (1 / 2 : ℚ) + (-1 / 2 : ℚ) * (-1 : ℚ) ^ m ∧
    (cnt (m + 3) (some (2, 1, 1) : St) : ℚ) = (1 : ℚ) + (1 / 2 : ℚ) * ((m : ℕ) : ℚ) ^ 1 + (1 : ℚ) * (-1 : ℚ) ^ m + (1 / 2 : ℚ) * ((m : ℕ) : ℚ) ^ 1 * (-1 : ℚ) ^ m ∧
    (cnt (m + 3) (some (2, 2, 0) : St) : ℚ) = 0 ∧
    (cnt (m + 3) (some (2, 2, 1) : St) : ℚ) = 0 ∧
    (cnt (m + 3) (some (2, 3, 0) : St) : ℚ) = 0 ∧
    (cnt (m + 3) (some (2, 3, 1) : St) : ℚ) = 0 ∧
    (cnt (m + 3) (some (3, 0, 0) : St) : ℚ) = (-1 / 2 : ℚ) + (-1 / 6 : ℚ) * (-1 : ℚ) ^ m + (2 / 3 : ℚ) * (2 : ℚ) ^ m ∧
    (cnt (m + 3) (some (3, 0, 1) : St) : ℚ) = (-1 : ℚ) + (-1 / 2 : ℚ) * ((m : ℕ) : ℚ) ^ 1 + (1 / 3 : ℚ) * (-1 : ℚ) ^ m + (1 / 6 : ℚ) * ((m : ℕ) : ℚ) ^ 1 * (-1 : ℚ) ^ m + (2 / 3 : ℚ) * (2 : ℚ) ^ m + (1 / 3 : ℚ) * ((m : ℕ) : ℚ) ^ 1 * (2 : ℚ) ^ m ∧
    (cnt (m + 3) (some (3, 1, 0) : St) : ℚ) = (-1 / 2 : ℚ) + (-1 / 6 : ℚ) * (-1 : ℚ) ^ m + (2 / 3 : ℚ) * (2 : ℚ) ^ m ∧
    (cnt (m + 3) (some (3, 1, 1) : St) : ℚ) = (-1 : ℚ) + (-1 / 2 : ℚ) * ((m : ℕ) : ℚ) ^ 1 + (1 / 3 : ℚ) * (-1 : ℚ) ^ m + (1 / 6 : ℚ) * ((m : ℕ) : ℚ) ^ 1 * (-1 : ℚ) ^ m + (2 / 3 : ℚ) * (2 : ℚ) ^ m + (1 / 3 : ℚ) * ((m : ℕ) : ℚ) ^ 1 * (2 : ℚ) ^ m ∧
    (cnt (m + 3) (some (3, 2, 0) : St) : ℚ) = (1 / 3 : ℚ) * (-1 : ℚ) ^ m + (2 / 3 : ℚ) * (2 : ℚ) ^ m ∧
    (cnt (m + 3) (some (3, 2, 1) : St) : ℚ) = (-2 / 3 : ℚ) * (-1 : ℚ) ^ m + (-1 / 3 : ℚ) * ((m : ℕ) : ℚ) ^ 1 * (-1 : ℚ) ^ m + (2 / 3 : ℚ) * (2 : ℚ) ^ m + (1 / 3 : ℚ) * ((m : ℕ) : ℚ) ^ 1 * (2 : ℚ) ^ m ∧
    (cnt (m + 3) (some (3, 3, 0) : St) : ℚ) = 0 ∧
    (cnt (m + 3) (some (3, 3, 1) : St) : ℚ) = 0 ∧
    (cnt (m + 3) (some (4, 0, 0) : St) : ℚ) = (1 / 4 : ℚ) + (1 / 24 : ℚ) * (-1 : ℚ) ^ m + (-2 / 3 : ℚ) * (2 : ℚ) ^ m + (3 / 8 : ℚ) * (3 : ℚ) ^ m ∧
    (cnt (m + 3) (some (4, 0, 1) : St) : ℚ) = (1 / 2 : ℚ) + (1 / 4 : ℚ) * ((m : ℕ) : ℚ) ^ 1 + (-1 / 12 : ℚ) * (-1 : ℚ) ^ m + (-1 / 24 : ℚ) * ((m : ℕ) : ℚ) ^ 1 * (-1 : ℚ) ^ m + (-2 / 3 : ℚ) * (2 : ℚ) ^ m + (-1 / 3 : ℚ) * ((m : ℕ) : ℚ) ^ 1 * (2 : ℚ) ^ m + (1 / 4 : ℚ) * (3 : ℚ) ^ m + (1 / 8 : ℚ) * ((m : ℕ) : ℚ) ^ 1 * (3 : ℚ) ^ m ∧
    (cnt (m + 3) (some (4, 1, 0) : St) : ℚ) = (1 / 4 : ℚ) + (1 / 24 : ℚ) * (-1 : ℚ) ^ m + (-2 / 3 : ℚ) * (2 : ℚ) ^ m + (3 / 8 : ℚ) * (3 : ℚ) ^ m ∧
    (cnt (m + 3) (some (4, 1, 1) : St) : ℚ) = (1 / 2 : ℚ) + (1 / 4 : ℚ) * ((m : ℕ) : ℚ) ^ 1 + (-1 / 12 : ℚ) * (-1 : ℚ) ^ m + (-1 / 24 : ℚ) * ((m : ℕ) : ℚ) ^ 1 * (-1 : ℚ) ^ m + (-2 / 3 : ℚ) * (2 : ℚ) ^ m + (-1 / 3 : ℚ) * ((m : ℕ) : ℚ) ^ 1 * (2 : ℚ) ^ m + (1 / 4 : ℚ) * (3 : ℚ) ^ m + (1 / 8 : ℚ) * ((m : ℕ) : ℚ) ^ 1 * (3 : ℚ) ^ m ∧
    (cnt (m + 3) (some (4, 2, 0) : St) : ℚ) = (1 / 4 : ℚ) + (1 / 24 : ℚ) * (-1 : ℚ) ^ m + (-2 / 3 : ℚ) * (2 : ℚ) ^ m + (3 / 8 : ℚ) * (3 : ℚ) ^ m ∧
    (cnt (m + 3) (some (4, 2, 1) : St) : ℚ) = (1 / 2 : ℚ) + (1 / 4 : ℚ) * ((m : ℕ) : ℚ) ^ 1 + (-1 / 12 : ℚ) * (-1 : ℚ) ^ m + (-1 / 24 : ℚ) * ((m : ℕ) : ℚ) ^ 1 * (-1 : ℚ) ^ m + (-2 / 3 : ℚ) * (2 : ℚ) ^ m + (-1 / 3 : ℚ) * ((m : ℕ) : ℚ) ^ 1 * (2 : ℚ) ^ m + (1 / 4 : ℚ) * (3 : ℚ) ^ m + (1 / 8 : ℚ) * ((m : ℕ) : ℚ) ^ 1 * (3 : ℚ) ^ m ∧
    (cnt (m + 3) (some (4, 3, 0) : St) : ℚ) = (-1 / 4 : ℚ) + (-1 / 8 : ℚ) * (-1 : ℚ) ^ m + (3 / 8 : ℚ) * (3 : ℚ) ^ m ∧
    (cnt (m + 3) (some (4, 3, 1) : St) : ℚ) = (-1 / 2 : ℚ) + (-1 / 4 : ℚ) * ((m : ℕ) : ℚ) ^ 1 + (1 / 4 : ℚ) * (-1 : ℚ) ^ m + (1 / 8 : ℚ) * ((m : ℕ) : ℚ) ^ 1 * (-1 : ℚ) ^ m + (1 / 4 : ℚ) * (3 : ℚ) ^ m + (1 / 8 : ℚ) * ((m : ℕ) : ℚ) ^ 1 * (3 : ℚ) ^ m := by
  induction m with
  | zero =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩ := V3
    simp only [Nat.zero_add, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39]
    norm_num
  | succ m ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩ := ih
    rw [show m + 1 + 3 = m + 3 + 1 by omega]
    simp only [P_0_0_0 (m + 3), P_0_0_1 (m + 3), P_0_1_0 (m + 3), P_0_1_1 (m + 3), P_0_2_0 (m + 3), P_0_2_1 (m + 3), P_0_3_0 (m + 3), P_0_3_1 (m + 3), P_1_0_0 (m + 3), P_1_0_1 (m + 3), P_1_1_0 (m + 3), P_1_1_1 (m + 3), P_1_2_0 (m + 3), P_1_2_1 (m + 3), P_1_3_0 (m + 3), P_1_3_1 (m + 3), P_2_0_0 (m + 3), P_2_0_1 (m + 3), P_2_1_0 (m + 3), P_2_1_1 (m + 3), P_2_2_0 (m + 3), P_2_2_1 (m + 3), P_2_3_0 (m + 3), P_2_3_1 (m + 3), P_3_0_0 (m + 3), P_3_0_1 (m + 3), P_3_1_0 (m + 3), P_3_1_1 (m + 3), P_3_2_0 (m + 3), P_3_2_1 (m + 3), P_3_3_0 (m + 3), P_3_3_1 (m + 3), P_4_0_0 (m + 3), P_4_0_1 (m + 3), P_4_1_0 (m + 3), P_4_1_1 (m + 3), P_4_2_0 (m + 3), P_4_2_1 (m + 3), P_4_3_0 (m + 3), P_4_3_1 (m + 3), List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring

theorem a_expl (n : ℕ) : a n = cnt n (some (0, 0, 1) : St) + cnt n (some (0, 1, 1) : St) + cnt n (some (0, 2, 1) : St) + cnt n (some (0, 3, 1) : St) + cnt n (some (1, 0, 1) : St) + cnt n (some (1, 1, 1) : St) + cnt n (some (1, 2, 1) : St) + cnt n (some (1, 3, 1) : St) + cnt n (some (2, 0, 1) : St) + cnt n (some (2, 1, 1) : St) + cnt n (some (2, 2, 1) : St) + cnt n (some (2, 3, 1) : St) + cnt n (some (3, 0, 1) : St) + cnt n (some (3, 1, 1) : St) + cnt n (some (3, 2, 1) : St) + cnt n (some (3, 3, 1) : St) + cnt n (some (4, 0, 1) : St) + cnt n (some (4, 1, 1) : St) + cnt n (some (4, 2, 1) : St) + cnt n (some (4, 3, 1) : St) := by
  have hnone : (if acc none then cnt n none else 0) = 0 := if_neg id
  rw [a_sum, Fintype.sum_option, hnone, zero_add]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_four, Fin.sum_univ_two, acc]
  norm_num
  omega

theorem aval (m : ℕ) : (a (m + 3) : ℚ) = (27 + 3 ^ (m + 3)) * (((m + 3 : ℕ) : ℚ) - 1) / 54 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩ := Hf m
  rw [a_expl]
  push_cast
  simp only [h1, h3, h5, h7, h9, h11, h13, h15, h17, h19, h21, h23, h25, h27, h29, h31, h33, h35, h37, h39]
  ring

theorem a1 : a 1 = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩ := V1
  rw [a_expl]
  simp only [h1, h3, h5, h7, h9, h11, h13, h15, h17, h19, h21, h23, h25, h27, h29, h31, h33, h35, h37, h39]

theorem a2 : a 2 = 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39⟩ := V2
  rw [a_expl]
  simp only [h1, h3, h5, h7, h9, h11, h13, h15, h17, h19, h21, h23, h25, h27, h29, h31, h33, h35, h37, h39]

theorem aval3 : (a 3 : ℚ) = 2 := by
  have h := aval 0
  norm_num at h
  exact h

theorem aval4 : (a 4 : ℚ) = 6 := by
  have h := aval 1
  norm_num at h
  exact h

theorem aval5 : (a 5 : ℚ) = 20 := by
  have h := aval 2
  norm_num at h
  exact h

theorem aval6 : (a 6 : ℚ) = 70 := by
  have h := aval 3
  norm_num at h
  exact h

end A229472P

open A229472P in
theorem OMA.solution : type_of% @OMA.S_oeis_a229472.main := by
  refine ⟨?_, fun n hn => ?_⟩
  · open PowerSeries in
    have hq : ∀ F : PowerSeries ℚ, F * ((1 - X) ^ 2 * (1 - 3 * X) ^ 2) = F - C (8 : ℚ) * (F * X ^ 1) + C (22 : ℚ) * (F * X ^ 2) - C (24 : ℚ) * (F * X ^ 3) + C (9 : ℚ) * (F * X ^ 4) := by
      intro F; simp only [map_ofNat]; ring
    have hr : (X ^ 2 * (1 - 6 * X + 12 * X ^ 2 - 8 * X ^ 3 + 3 * X ^ 4) : PowerSeries ℚ) = X ^ 2 - C (6 : ℚ) * X ^ 3 + C (12 : ℚ) * X ^ 4 - C (8 : ℚ) * X ^ 5 + C (3 : ℚ) * X ^ 6 := by
      simp only [map_ofNat]; ring
    rw [hq, hr]
    ext n
    simp only [map_add, map_sub, coeff_mul_X_pow', coeff_C_mul, coeff_mk]
    by_cases hn : n < 7
    · interval_cases n <;> simp [a1, a2, aval3, aval4, aval5, aval6] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      simp only [show m + 7 - 1 = m + 3 + 3 by omega, show m + 7 - 2 = m + 2 + 3 by omega, show m + 7 - 3 = m + 1 + 3 by omega, show m + 7 - 4 = m + 0 + 3 by omega, show 1 ≤ m + 7 by omega, show 2 ≤ m + 7 by omega, show 3 ≤ m + 7 by omega, show 4 ≤ m + 7 by omega, if_true]
      rw [show m + 7 = m + 4 + 3 by omega]
      simp [aval]
      ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [aval]
