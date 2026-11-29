import OMAStatements.S_oeis_a359493
import Mathlib

open OMA.S_oeis_a359493

def Rr (L : List ℚ) : List ℚ := List.zipWith (· / ·) L L.tail

theorem ratioRow_succ (s : ℕ) (L : List ℚ) : ratioRow (s + 1) L = ratioRow s (Rr L) := rfl

theorem len_Rr (L : List ℚ) : (Rr L).length = L.length - 1 := by simp [Rr]

theorem get_Rr (L : List ℚ) (i : ℕ) (h : i + 1 < L.length) :
    (Rr L).getD i 0 = L.getD i 0 / L.getD (i + 1) 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [len_Rr]; omega), List.getD_eq_getElem _ _ (by omega),
    List.getD_eq_getElem _ _ h]
  simp [Rr, List.getElem_zipWith, List.getElem_tail]

def MS (c : ℚ) (L : List ℚ) : Prop := ∀ i j, i + j + 1 = L.length → L.getD i 0 * L.getD j 0 = c
def Pal (L : List ℚ) : Prop := ∀ i j, i + j + 1 = L.length → L.getD i 0 = L.getD j 0
def Pos (L : List ℚ) : Prop := ∀ i, i < L.length → 0 < L.getD i 0

theorem pos_Rr (L : List ℚ) (h : Pos L) : Pos (Rr L) := by
  intro i hi
  rw [len_Rr] at hi
  rw [get_Rr L i (by omega)]
  exact div_pos (h i (by omega)) (h (i + 1) (by omega))

theorem pal_Rr (c : ℚ) (L : List ℚ) (hp : Pos L) (h : MS c L) : Pal (Rr L) := by
  intro i j hij
  rw [len_Rr] at hij
  rw [get_Rr L i (by omega), get_Rr L j (by omega)]
  have h1 := h i (j + 1) (by omega)
  have h2 := h (i + 1) j (by omega)
  have p2 := hp (i + 1) (by omega)
  have p4 := hp (j + 1) (by omega)
  rw [div_eq_div_iff p2.ne' p4.ne']
  linear_combination h1 - h2

theorem ms_Rr (L : List ℚ) (hp : Pos L) (h : Pal L) : MS 1 (Rr L) := by
  intro i j hij
  rw [len_Rr] at hij
  rw [get_Rr L i (by omega), get_Rr L j (by omega)]
  have h1 := h (i + 1) j (by omega)
  have h2 := h i (j + 1) (by omega)
  have p3 := hp j (by omega)
  have p4 := hp (j + 1) (by omega)
  rw [h1, h2]
  field_simp

theorem main_ind (m : ℕ) : ∀ L : List ℚ, L.length = 2 * m + 1 → Pos L → MS 1 L →
    (ratioRow (2 * m) L).head? = some 1 := by
  induction m with
  | zero =>
    intro L hl hp hm
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl
    have h1 := hm 0 0 (by simp)
    have h2 := hp 0 (by simp)
    simp only [List.getD_cons_zero] at h1 h2
    have : x = 1 := by nlinarith
    simp [ratioRow, this]
  | succ m ih =>
    intro L hl hp hm
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, ratioRow_succ, ratioRow_succ]
    apply ih
    · rw [len_Rr, len_Rr]; omega
    · exact pos_Rr _ (pos_Rr _ hp)
    · exact ms_Rr _ (pos_Rr _ hp) (pal_Rr 1 L hp hm)

def l0 : List ℕ := [1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27, 32, 36, 48, 54, 64, 72, 81, 96, 108,
  144, 162, 192, 216, 243, 288, 324, 432, 486, 576, 648, 729, 864, 972, 1296, 1458, 1728, 1944,
  2592, 2916, 3888, 5184, 5832, 7776, 11664, 15552, 23328, 46656]

theorem hdiv : Nat.divisors 46656 = l0.toFinset := by
  unfold l0; decide +kernel

theorem hsort : (Nat.divisors 46656).sort = l0 := by
  rw [hdiv]
  exact (List.toFinset_sort _ (by unfold l0; decide)).mpr (by unfold l0; decide)

theorem hrow : divisorRow 46656 = l0.map (fun d : ℕ => (d : ℚ)) := by
  unfold divisorRow
  rw [hsort]

theorem l0_ms : ∀ i : Fin 49, l0.getD i 0 * l0.getD (48 - i) 0 = 46656 := by
  unfold l0; decide

theorem l0_pos : ∀ i : Fin 49, 0 < l0.getD i 0 := by
  unfold l0; decide

theorem getD_map0 (i : ℕ) : (l0.map (fun d : ℕ => (d : ℚ))).getD i 0 = ((l0.getD i 0 : ℕ) : ℚ) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l0[i]? <;> simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a359493.main) := by
  intro h
  have hlen : (l0.map (fun d : ℕ => (d : ℚ))).length = 49 := by simp [l0]
  have hP : Pos (l0.map (fun d : ℕ => (d : ℚ))) := by
    intro i hi
    rw [hlen] at hi
    rw [getD_map0]
    exact_mod_cast l0_pos ⟨i, hi⟩
  have hM : MS 46656 (l0.map (fun d : ℕ => (d : ℚ))) := by
    intro i j hij
    rw [hlen] at hij
    rw [getD_map0, getD_map0, show j = 48 - i by omega]
    exact_mod_cast l0_ms ⟨i, by omega⟩
  have hB : IsA359493 46656 := by
    refine ⟨by norm_num, ?_⟩
    unfold bottom
    simp only
    rw [hrow, hlen, show 49 - 1 = 2 * 23 + 1 + 1 by norm_num, ratioRow_succ, ratioRow_succ]
    apply main_ind
    · rw [len_Rr, len_Rr, hlen]
    · exact pos_Rr _ (pos_Rr _ hP)
    · exact ms_Rr _ (pos_Rr _ hP) (pal_Rr _ _ hP hM)
  have hA : IsA124581 46656 := by
    refine ⟨⟨36, by norm_num, by norm_num⟩, ?_⟩
    unfold Nat.Abundant
    have hsub : ({23328, 15552, 11664} : Finset ℕ) ⊆ Nat.properDivisors 46656 := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Nat.mem_properDivisors]
      rcases hd with rfl | rfl | rfl <;> norm_num
    have := Finset.sum_le_sum_of_subset hsub (f := id)
    simp only [id] at this
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at this
    omega
  exact h 46656 hA hB
