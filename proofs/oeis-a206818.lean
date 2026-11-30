import OMAStatements.S_oeis_a206818
import Mathlib

open OMA.S_oeis_a206818

namespace A206818P

noncomputable def G (m : ℕ) : ℝ := (m : ℝ) / Real.log m

lemma f1_ge (j : ℕ) : (j : ℝ) ≤ f1 j := by
  unfold f1
  have : (0 : ℝ) ≤ (Nat.primeCounting j : ℝ) := Nat.cast_nonneg _
  linarith

lemma f2_ge (k : ℕ) : (k : ℝ) ≤ f2 k := by
  unfold f2
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have : 0 ≤ ((k : ℝ) + 1) / Real.log ((k : ℝ) + 1) :=
    div_nonneg (by linarith) (Real.log_nonneg (by linarith))
  linarith

lemma fin (v : ℝ) : {x ∈ U | x ≤ v}.Finite := by
  apply (((Set.finite_Iic (⌈v⌉₊)).image f1).union ((Set.finite_Iic (⌈v⌉₊)).image f2)).subset
  rintro x ⟨hx, hxv⟩
  have hc := Nat.le_ceil v
  rcases hx with ⟨j, -, rfl⟩ | ⟨k, -, rfl⟩
  · left
    refine ⟨j, ?_, rfl⟩
    have := f1_ge j
    have h : (j : ℝ) ≤ (⌈v⌉₊ : ℝ) := by linarith
    exact_mod_cast h
  · right
    refine ⟨k, ?_, rfl⟩
    have := f2_ge k
    have h : (k : ℝ) ≤ (⌈v⌉₊ : ℝ) := by linarith
    exact_mod_cast h

lemma pos_sub (a b : ℝ) (hab : a ≤ b) :
    (pos b : ℤ) - pos a = ({x ∈ U | a < x ∧ x ≤ b}.ncard : ℤ) := by
  have hU : {x ∈ U | x ≤ b} = {x ∈ U | x ≤ a} ∪ {x ∈ U | a < x ∧ x ≤ b} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : x ≤ a
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, lt_of_not_ge h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, le_trans h2 hab⟩
      · exact ⟨h1, h3⟩
  have hd : Disjoint {x ∈ U | x ≤ a} {x ∈ U | a < x ∧ x ≤ b} := by
    rw [Set.disjoint_left]
    rintro x ⟨_, h1⟩ ⟨_, h2, _⟩
    linarith
  unfold pos
  rw [hU, Set.ncard_union_eq hd (fin a) ((fin b).subset (by rintro x ⟨h1, _, h3⟩; exact ⟨h1, h3⟩))]
  push_cast
  ring

lemma count_bound (a b p q r : ℝ) (hab : a < b) (hb : b ∈ U)
    (hsub : ∀ x ∈ U, a < x → x ≤ b → x = p ∨ x = q ∨ x = r) :
    (pos b : ℤ) - pos a = 1 ∨ (pos b : ℤ) - pos a = 2 ∨ (pos b : ℤ) - pos a = 3 := by
  rw [pos_sub a b hab.le]
  have hfS : {x ∈ U | a < x ∧ x ≤ b}.Finite :=
    (fin b).subset (by rintro x ⟨h1, _, h3⟩; exact ⟨h1, h3⟩)
  have h1 : 0 < {x ∈ U | a < x ∧ x ≤ b}.ncard := (Set.ncard_pos hfS).2 ⟨b, hb, hab, le_rfl⟩
  have h3 : {x ∈ U | a < x ∧ x ≤ b}.ncard ≤ 3 := by
    have hsub' : {x ∈ U | a < x ∧ x ≤ b} ⊆ (({p, q, r} : Finset ℝ) : Set ℝ) := by
      rintro x ⟨hx, h1, h2⟩
      rcases hsub x hx h1 h2 with h | h | h <;> simp [h]
    calc {x ∈ U | a < x ∧ x ≤ b}.ncard ≤ (({p, q, r} : Finset ℝ) : Set ℝ).ncard :=
          Set.ncard_le_ncard hsub' (Finset.finite_toSet _)
      _ = ({p, q, r} : Finset ℝ).card := Set.ncard_coe_finset _
      _ ≤ 3 := Finset.card_le_three
  omega

lemma log_gt_one {m : ℕ} (hm : 3 ≤ m) : 1 < Real.log m := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

lemma G1 {m : ℕ} (hm : 3 ≤ m) : G m ≤ G (m + 1) := by
  unfold G
  push_cast
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 := log_gt_one hm
  have h2 : Real.log ((m : ℝ) + 1) - Real.log m ≤ 1 / m := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have := Real.log_le_sub_one_of_pos (show 0 < ((m : ℝ) + 1) / m from div_pos (by linarith) (by linarith))
    have e : ((m : ℝ) + 1) / m - 1 = 1 / m := by
      field_simp
      ring
    linarith
  have h3 : 0 < Real.log ((m : ℝ) + 1) := Real.log_pos (by linarith)
  rw [div_le_div_iff₀ (by linarith) h3]
  have h4 : (m : ℝ) * (Real.log ((m : ℝ) + 1) - Real.log m) ≤ 1 := by
    calc (m : ℝ) * (Real.log ((m : ℝ) + 1) - Real.log m) ≤ m * (1 / m) := by gcongr
      _ = 1 := by field_simp
  nlinarith

lemma G1' {m : ℕ} (hm : 3 ≤ m) : G (m + 1) - G m < 1 := by
  unfold G
  push_cast
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 := log_gt_one hm
  have h5 : Real.log m ≤ Real.log ((m : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
  have h6 : ((m : ℝ) + 1) / Real.log ((m : ℝ) + 1) ≤ ((m : ℝ) + 1) / Real.log m :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) h5
  have h7 : ((m : ℝ) + 1) / Real.log m - m / Real.log m = 1 / Real.log m := by
    field_simp
    ring
  have h8 : 1 / Real.log m < 1 := by
    rw [div_lt_one (by linarith)]
    exact h1
  linarith

lemma num2 : G 3 - G 2 < 1 ∧ -1 < G 3 - G 2 ∧ G 2 = G 4 := by
  unfold G
  simp only [Nat.cast_ofNat]
  have l2 := Real.log_two_gt_d9
  have l3 : 1 < Real.log 3 := by
    have := log_gt_one (m := 3) le_rfl
    simpa using this
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have l34 : Real.log 3 < 2 * Real.log 2 := by
    rw [← l4]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have e8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have e9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have l89 : 3 * Real.log 2 < 2 * Real.log 3 := by
    rw [← e8, ← e9]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  rw [l4]
  have p2 : 0 < Real.log 2 := by linarith
  have p3 : 0 < Real.log 3 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_sub_div _ _ p3.ne' p2.ne', div_lt_one (by positivity)]
    nlinarith
  · rw [div_sub_div _ _ p3.ne' p2.ne', lt_div_iff₀ (by positivity)]
    nlinarith
  · field_simp
    ring

lemma P1 {m : ℕ} (hm : 2 ≤ m) : G (m + 1) - G m < 1 ∧ -1 < G (m + 1) - G m := by
  rcases (show m = 2 ∨ 3 ≤ m by omega) with h | h
  · subst h
    exact ⟨num2.1, num2.2.1⟩
  · exact ⟨G1' h, by linarith [G1 h]⟩

lemma P3 {m : ℕ} (hm : 2 ≤ m) : G m ≤ G (m + 2) := by
  rcases (show m = 2 ∨ 3 ≤ m by omega) with h | h
  · subst h
    exact num2.2.2.le
  · exact (G1 h).trans (G1 (by omega : 3 ≤ m + 1))

lemma f2_eq (k : ℕ) : f2 k = k + G (k + 1) := by
  unfold f2 G
  push_cast
  rfl

lemma f2_step (k : ℕ) (hk : 1 ≤ k) : f2 k < f2 (k + 1) ∧ f2 (k + 1) < f2 k + 2 := by
  have := P1 (show 2 ≤ k + 1 by omega)
  rw [f2_eq, f2_eq]
  push_cast
  constructor <;> linarith [this.1, this.2]

lemma f2_two (k : ℕ) (hk : 1 ≤ k) : f2 k + 2 ≤ f2 (k + 2) := by
  have := P3 (show 2 ≤ k + 1 by omega)
  rw [f2_eq, f2_eq]
  push_cast
  linarith

lemma f1_step (j : ℕ) : f1 j + 1 ≤ f1 (j + 1) ∧ f1 (j + 1) ≤ f1 j + 2 := by
  unfold f1
  have : Nat.primeCounting (j + 1) = Nat.primeCounting j + if Nat.Prime (j + 1) then 1 else 0 := by
    rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting_eq_primeCounting'_succ]
    exact Nat.count_succ (p := Nat.Prime) (j + 1)
  rw [this]
  split_ifs <;> push_cast <;> constructor <;> linarith

lemma smono (h : ℕ → ℝ) (H : ∀ k, 1 ≤ k → h k < h (k + 1)) :
    ∀ k l, 1 ≤ k → k < l → h k < h l := by
  intro k l hk hkl
  induction l with
  | zero => omega
  | succ l ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hkl with h' | h'
    · exact (ih h').trans (H l (by omega))
    · subst h'
      exact H k hk

lemma first (h : ℕ → ℝ) (a : ℝ) (hex : ∃ k, 1 ≤ k ∧ a < h k) :
    ∃ k0, 1 ≤ k0 ∧ a < h k0 ∧ ∀ k, 1 ≤ k → k < k0 → h k ≤ a := by
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun k hk hlt => ?_⟩
  have := @Nat.find_min (fun k => 1 ≤ k ∧ a < h k) _ hex k hlt
  push_neg at this
  exact this hk

lemma part1 (n : ℕ) (hn : 1 ≤ n) : d1 n = 1 ∨ d1 n = 2 ∨ d1 n = 3 := by
  obtain ⟨k0, hk0, ha, hmin⟩ := first f2 (f1 n) ⟨⌈f1 n⌉₊ + 1, by omega, by
    have h1 := f2_ge (⌈f1 n⌉₊ + 1)
    have h2 := Nat.le_ceil (f1 n)
    push_cast at h1
    linarith⟩
  have hs1 := f1_step n
  have hmono2 := smono f2 (fun k hk => (f2_step k hk).1)
  have hmono1 := smono f1 (fun k _ => by linarith [(f1_step k).1])
  unfold d1 p1
  refine count_bound (f1 n) (f1 (n + 1)) (f1 (n + 1)) (f2 k0) (f2 (k0 + 1)) (by linarith)
    (Or.inl ⟨n + 1, by omega, rfl⟩) ?_
  rintro x (⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩) h1 h2
  · left
    rcases lt_trichotomy j (n + 1) with h | h | h
    · exfalso
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
      · have := hmono1 j n hj h'
        linarith
      · subst h'
        linarith
    · rw [h]
    · have := hmono1 (n + 1) j (by omega) h
      linarith
  · right
    by_cases hlt : k < k0
    · have := hmin k hk hlt
      linarith
    by_cases hk2 : k0 + 2 ≤ k
    · exfalso
      have h3 := f2_two k0 hk0
      have : f2 (k0 + 2) ≤ f2 k := by
        rcases Nat.lt_or_ge (k0 + 2) k with h' | h'
        · exact (hmono2 _ _ (by omega) h').le
        · rw [show k = k0 + 2 by omega]
      linarith
    · rcases (show k = k0 ∨ k = k0 + 1 by omega) with h | h
      · left
        rw [h]
      · right
        rw [h]

lemma part2 (n : ℕ) (hn : 1 ≤ n) : d2 n = 1 ∨ d2 n = 2 ∨ d2 n = 3 := by
  obtain ⟨j0, hj0, ha, hmin⟩ := first f1 (f2 n) ⟨⌈f2 n⌉₊ + 1, by omega, by
    have h1 := f1_ge (⌈f2 n⌉₊ + 1)
    have h2 := Nat.le_ceil (f2 n)
    push_cast at h1
    linarith⟩
  have hs := f2_step n hn
  have hmono2 := smono f2 (fun k hk => (f2_step k hk).1)
  have hmono1 := smono f1 (fun k _ => by linarith [(f1_step k).1])
  unfold d2 p2
  refine count_bound (f2 n) (f2 (n + 1)) (f2 (n + 1)) (f1 j0) (f1 (j0 + 1)) hs.1
    (Or.inr ⟨n + 1, by omega, rfl⟩) ?_
  rintro x (⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩) h1 h2
  · right
    by_cases hlt : j < j0
    · have := hmin j hj hlt
      linarith
    by_cases hj2 : j0 + 2 ≤ j
    · exfalso
      have h3 : f1 j0 + 2 ≤ f1 (j0 + 2) := by linarith [(f1_step j0).1, (f1_step (j0 + 1)).1]
      have : f1 (j0 + 2) ≤ f1 j := by
        rcases Nat.lt_or_ge (j0 + 2) j with h' | h'
        · exact (hmono1 _ _ (by omega) h').le
        · rw [show j = j0 + 2 by omega]
      linarith
    · rcases (show j = j0 ∨ j = j0 + 1 by omega) with h | h
      · left
        rw [h]
      · right
        rw [h]
  · left
    rcases lt_trichotomy k (n + 1) with h | h | h
    · exfalso
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
      · have := hmono2 k n hk h'
        linarith
      · subst h'
        linarith
    · rw [h]
    · have := hmono2 (n + 1) k (by omega) h
      linarith

end A206818P

theorem OMA.solution : type_of% @OMA.S_oeis_a206818.main :=
  ⟨A206818P.part1, A206818P.part2⟩
