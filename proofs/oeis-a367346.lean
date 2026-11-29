import OMAStatements.S_oeis_a367346
import Mathlib

open OMA.S_oeis_a367346

theorem a367_gl (l : List ℕ) (a b : ℕ) (h : l ≠ []) : l.getLastD a = l.getLastD b := by
  cases l with
  | nil => exact absurd rfl h
  | cons x l => rfl

theorem a367_small (m : ℕ) (hm : m < 10) : lead m = m := by
  unfold lead
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  · rw [Nat.digits_of_lt 10 m (by omega) hm]; rfl

theorem a367_big (m : ℕ) (hm : 10 ≤ m) : lead m = lead (m / 10) := by
  unfold lead
  rw [Nat.digits_def' (by norm_num) (by omega)]
  rw [List.getLastD_cons]
  apply a367_gl
  rw [Nat.digits_def' (by norm_num) (by omega)]
  simp

theorem a367_A1 : ∀ j m L : ℕ, 1 ≤ L → L ≤ 9 → L * 10 ^ j ≤ m → m < (L + 1) * 10 ^ j →
    lead m = L := by
  intro j
  induction j with
  | zero =>
    intro m L _ hL h1 h2
    simp at h1 h2
    rw [a367_small m (by omega)]; omega
  | succ j ih =>
    intro m L hL1 hL h1 h2
    have hp : 1 ≤ 10 ^ j := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ, ← mul_assoc] at h1 h2
    have h3 : L * 10 ^ j ≥ 1 := Nat.mul_pos (by omega) (by omega)
    rw [a367_big m (by omega)]
    apply ih _ _ hL1 hL
    · rw [Nat.le_div_iff_mul_le (by norm_num)]; exact h1
    · rw [Nat.div_lt_iff_lt_mul (by norm_num)]; exact h2

theorem a367_A2 : ∀ m : ℕ, 1 ≤ m →
    1 ≤ lead m ∧ lead m ≤ 9 ∧ ∃ j, lead m * 10 ^ j ≤ m ∧ m < (lead m + 1) * 10 ^ j := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h10 : m < 10
    · rw [a367_small m h10]
      exact ⟨hm, by omega, 0, by simp, by simp⟩
    · rw [a367_big m (by omega)]
      obtain ⟨h1, h2, j, h3, h4⟩ := ih (m / 10) (by omega) (by omega)
      refine ⟨h1, h2, j + 1, ?_, ?_⟩
      · rw [pow_succ, ← mul_assoc]
        rw [Nat.le_div_iff_mul_le (by norm_num)] at h3; exact h3
      · rw [pow_succ, ← mul_assoc]
        rw [Nat.div_lt_iff_lt_mul (by norm_num)] at h4; exact h4

theorem a367_key (N y1 y2 a b : ℕ) (hN : 1 ≤ N) (hy1 : 1 ≤ y1) (hy : y1 < y2) (hy2 : y2 ≤ 9)
    (h1 : y1 * 10 ^ a ≤ N + y1) (h2 : N + y1 < (y1 + 1) * 10 ^ a)
    (h3 : y2 * 10 ^ b ≤ N + y2) (h4 : N + y2 < (y2 + 1) * 10 ^ b) :
    1 ≤ a ∧ y2 = y1 + 1 ∧ N + y1 + 1 = (y1 + 1) * 10 ^ a := by
  have hP : 1 ≤ 10 ^ a := Nat.one_le_pow _ _ (by norm_num)
  have hQ : 1 ≤ 10 ^ b := Nat.one_le_pow _ _ (by norm_num)
  rcases lt_trichotomy a b with hab | rfl | hab
  · exfalso
    have e1 : 10 * 10 ^ a ≤ 10 ^ b := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hab
    have e2 : 2 * 10 ^ b ≤ y2 * 10 ^ b := Nat.mul_le_mul_right _ (by omega)
    have e3 : (y1 + 1) * 10 ^ a ≤ 9 * 10 ^ a := Nat.mul_le_mul_right _ (by omega)
    omega
  · have ha : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h; simp at h1 h2; omega
      · exact h
    have hP10 : 10 ≤ 10 ^ a := by
      calc 10 = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    have hy21 : y2 = y1 + 1 := by
      by_contra hne
      have e1 : (y1 + 2) * 10 ^ a ≤ y2 * 10 ^ a := Nat.mul_le_mul_right _ (by omega)
      have e2 : (y1 + 2) * 10 ^ a = (y1 + 1) * 10 ^ a + 10 ^ a := by ring
      omega
    subst hy21
    exact ⟨ha, rfl, by omega⟩
  · exfalso
    have e1 : 10 * 10 ^ b ≤ 10 ^ a := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hab
    have e2 : 10 ^ a ≤ y1 * 10 ^ a := Nat.le_mul_of_pos_left _ (by omega)
    have e3 : (y2 + 1) * 10 ^ b ≤ 10 * 10 ^ b := Nat.mul_le_mul_right _ (by omega)
    omega

theorem a367_rep (i : ℕ) : Nat.ofDigits 10 (List.replicate i 9) + 1 = 10 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

theorem a367_of (d i : ℕ) :
    Nat.ofDigits 10 ([9 - d, d] ++ List.replicate i 9 ++ [d]) + 100 =
      9 - d + 10 * d + 100 * 10 ^ i + 100 * 10 ^ i * d := by
  rw [Nat.ofDigits_append, Nat.ofDigits_append]
  have h := a367_rep i
  simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate]
  norm_num
  rw [pow_add]
  norm_num
  omega

theorem a367_child (k m : ℕ) (hk : 0 < k) (h : IsCommaChild k m) :
    1 ≤ lead m ∧ lead m ≤ 9 ∧ ∃ j, lead m * 10 ^ j ≤ k + 10 * (k % 10) + lead m ∧
      k + 10 * (k % 10) + lead m < (lead m + 1) * 10 ^ j := by
  unfold IsCommaChild at h
  have := a367_A2 m (by omega)
  rw [← h]
  exact this

theorem OMA.solution : type_of% @OMA.S_oeis_a367346.main := by
  intro k hk
  constructor
  · rintro ⟨m1, m2, hne, h1, h2⟩
    obtain ⟨a1, b1, j1, c1, d1⟩ := a367_child k m1 hk h1
    obtain ⟨a2, b2, j2, c2, d2⟩ := a367_child k m2 hk h2
    have hne' : lead m1 ≠ lead m2 := by
      intro e; unfold IsCommaChild at h1 h2; rw [e] at h1; omega
    have fin : ∀ y a, 1 ≤ y → y ≤ 8 → 1 ≤ a →
        k + 10 * (k % 10) + y + 1 = (y + 1) * 10 ^ a → InFamily k := by
      intro y a hy1 hy8 ha he
      unfold InFamily
      obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
      rcases i with _ | i
      · rw [zero_add, pow_one] at he
        clear * - he hy1 hy8
        have : k = 14 ∨ k = 33 ∨ k = 52 ∨ k = 71 := by interval_cases y <;> omega
        tauto
      · right; right; right; right
        refine ⟨y, i, hy1, hy8, ?_⟩
        have hq : 1 ≤ 10 ^ i := Nat.one_le_pow _ _ (by norm_num)
        have hof := a367_of y i
        rw [show i + 1 + 1 = 2 + i by ring, pow_add] at he
        have hk' : k = Nat.ofDigits 10 ([9 - y, y] ++ List.replicate i 9 ++ [y]) := by
          interval_cases y <;> omega
        rw [hk', Nat.digits_ofDigits _ (by norm_num)]
        · intro x hx
          simp at hx
          omega
        · intro _
          simp
          omega
    rcases lt_or_gt_of_ne hne' with hl | hl
    · obtain ⟨ha, -, he⟩ := a367_key _ _ _ _ _ (by omega) a1 hl b2 c1 d1 c2 d2
      exact fin _ _ a1 (by omega) ha he
    · obtain ⟨ha, -, he⟩ := a367_key _ _ _ _ _ (by omega) a2 hl b1 c2 d2 c1 d1
      exact fin _ _ a2 (by omega) ha he
  · intro hf
    unfold IsCommaChild
    have two : ∀ y j, 1 ≤ y → y ≤ 8 → y * 10 ^ j ≤ k + 10 * (k % 10) + y →
        k + 10 * (k % 10) + y + 1 = (y + 1) * 10 ^ j →
        ∃ m₁ m₂ : ℕ, m₁ ≠ m₂ ∧ m₁ = k + 10 * (k % 10) + lead m₁ ∧
          m₂ = k + 10 * (k % 10) + lead m₂ := by
      intro y j hy1 hy8 hl he
      refine ⟨k + 10 * (k % 10) + y, k + 10 * (k % 10) + (y + 1), by omega, ?_, ?_⟩
      · rw [a367_A1 j _ y hy1 (by omega) hl (by omega)]
      · rw [a367_A1 j _ (y + 1) (by omega) (by omega) (by omega)]
        have : (y + 1 + 1) * 10 ^ j = (y + 1) * 10 ^ j + 10 ^ j := by ring
        have : 1 ≤ 10 ^ j := Nat.one_le_pow _ _ (by norm_num)
        omega
    rcases hf with rfl | rfl | rfl | rfl | ⟨d, i, hd1, hd8, hdig⟩
    · exact two 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact two 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact two 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact two 8 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have hk' := Nat.ofDigits_digits 10 k
      rw [hdig] at hk'
      have hof := a367_of d i
      have hq : 1 ≤ 10 ^ i := Nat.one_le_pow _ _ (by norm_num)
      apply two d (2 + i) hd1 hd8
      · rw [pow_add]; interval_cases d <;> omega
      · rw [pow_add]; interval_cases d <;> omega
