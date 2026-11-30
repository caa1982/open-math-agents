import OMAStatements.S_mo_498751
import Mathlib

open OMA.S_mo_498751

def G498 (n : ℕ) : ℕ := min (827 * n % 991) (991 - 827 * n % 991)

lemma gap498_eq (b : ℕ) (hb : 4 ≤ b) : gap b = G498 b := by
  unfold gap
  rw [dif_pos (by omega)]
  apply le_antisymm
  · by_cases h : 827 * b % 991 ≤ 991 - 827 * b % 991
    · refine le_trans (Finset.inf'_le _ (b := 827 * b / 991) ?_) ?_
      · rw [Finset.mem_Ico]; omega
      · unfold G498; omega
    · refine le_trans (Finset.inf'_le _ (b := 827 * b / 991 + 1) ?_) ?_
      · rw [Finset.mem_Ico]; omega
      · unfold G498; omega
  · apply Finset.le_inf'
    intro a _
    have h1 := Nat.div_add_mod (827 * b) 991
    have h2 := Nat.mod_lt (827 * b) (show 991 > 0 by norm_num)
    unfold G498
    rcases le_or_gt a (827 * b / 991) with h | h
    · have : 991 * a ≤ 991 * (827 * b / 991) := Nat.mul_le_mul_left _ h
      omega
    · have : 991 * (827 * b / 991 + 1) ≤ 991 * a := Nat.mul_le_mul_left _ h
      omega

lemma modh498 (x y : ℕ) (h : x % 991 = y % 991) : G498 x = G498 y := by
  unfold G498; rw [Nat.mul_mod, h, ← Nat.mul_mod]

lemma gap498_two : gap 2 = 663 := by decide
lemma gap498_three : gap 3 = 499 := by decide

lemma err498_lt (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    err x < err y ↔ gap x * y < gap y * x := by
  unfold err
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [show (gap x : ℝ) * (991 * (y : ℝ)) = ((gap x * y * 991 : ℕ) : ℝ) by push_cast; ring,
    show (gap y : ℝ) * (991 * (x : ℝ)) = ((gap y * x * 991 : ℕ) : ℝ) by push_cast; ring,
    Nat.cast_lt]
  constructor <;> intro h <;> nlinarith

lemma big498 (u v w b : ℕ) (hu : u ≤ 495) (hb : 3000 ≤ b) :
    (u * (b - 6) < v * b ∧ u * (b + 6) < w * b) ↔ ((u ≤ v ∧ 0 < v) ∧ u < w) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 6 := ⟨b - 6, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hc : 2994 ≤ c := by omega
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_contra h
      push_neg at h
      nlinarith
    · by_contra h
      push_neg at h
      have : v = 0 := by omega
      subst this
      simp at h1
    · by_contra h
      push_neg at h
      nlinarith
  · rintro ⟨⟨h1, h2⟩, h3⟩
    constructor
    · nlinarith
    · nlinarith

set_option maxRecDepth 100000 in
lemma table498 : ∀ m < 991,
    (((G498 m ≤ G498 (m + 985) ∧ 0 < G498 (m + 985)) ∧ G498 m < G498 (m + 6)) ↔
      m ∈ ([0,139,284,423,568,707,852] : List ℕ)) := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma fin498 : ∀ b < 3000, 10 ≤ b →
    ((G498 b * (b - 6) < G498 (b - 6) * b ∧ G498 b * (b + 6) < G498 (b + 6) * b) ↔
      b % 991 ∈ ([0,139,284,423,568,707,852] : List ℕ)) := by
  decide +kernel

lemma circ498 (b : ℕ) :
    ‖((5 * ((b % 6 : ℕ) : ℝ) / 6 + 7 * (b : ℝ) / (6 * 991) : ℝ) : UnitAddCircle)‖ =
      (G498 b : ℝ) / 991 := by
  have hs1 : 991 * ((827 * b + 495) / 991) ≤ 827 * b + 495 := Nat.mul_div_le _ _
  have hs2 : 827 * b + 495 < 991 * ((827 * b + 495) / 991) + 991 := by
    have := Nat.mod_lt (827 * b + 495) (show 991 > 0 by norm_num)
    have := Nat.div_add_mod (827 * b + 495) 991
    omega
  have hz : ((G498 b : ℕ) : ℤ) = |827 * (b : ℤ) - 991 * (((827 * b + 495) / 991 : ℕ) : ℤ)| := by
    have h1 := Nat.div_add_mod (827 * b) 991
    have h2 := Nat.mod_lt (827 * b) (show 991 > 0 by norm_num)
    by_cases hr : 827 * b % 991 ≤ 495
    · have hs : (827 * b + 495) / 991 = 827 * b / 991 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [hs]; unfold G498; rw [min_eq_left (by omega), abs_of_nonneg (by omega)]; omega
    · have hs : (827 * b + 495) / 991 = 827 * b / 991 + 1 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [hs]; unfold G498; rw [min_eq_right (by omega), abs_of_nonpos (by push_cast; omega)]
      push_cast; omega
  generalize (827 * b + 495) / 991 = s at hs1 hs2 hz
  rw [AddCircle.norm_eq]
  simp only [inv_one, one_mul, mul_one]
  set x : ℝ := 5 * ((b % 6 : ℕ) : ℝ) / 6 + 7 * (b : ℝ) / (6 * 991) with hxdef
  set q : ℕ := b / 6
  have hb : (b : ℝ) = 6 * (q : ℝ) + ((b % 6 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod b 6).symm
  have hx : 991 * x = 827 * (b : ℝ) - 4955 * (q : ℝ) := by
    rw [hxdef]; field_simp; linarith
  have hs1' : (991 : ℝ) * s ≤ 827 * b + 495 := by exact_mod_cast hs1
  have hs2' : (827 : ℝ) * b + 496 ≤ 991 * s + 991 := by
    exact_mod_cast (show 827 * b + 496 ≤ 991 * s + 991 by omega)
  have hr : round x = (s : ℤ) - 5 * (q : ℤ) := by
    rw [round_eq, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [hr]
  push_cast
  have hz' : (G498 b : ℝ) = |827 * (b : ℝ) - 991 * (s : ℝ)| := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hz
    push_cast at this
    exact this
  rw [hz']
  have : x - ((s : ℝ) - 5 * (q : ℝ)) = (827 * (b : ℝ) - 991 * (s : ℝ)) / 991 := by
    field_simp; linarith
  rw [this, abs_div]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_498751.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    unfold branch
    apply ContinuousOn.div _ continuousOn_id (fun x hx => ne_of_gt hx)
    apply Continuous.continuousOn
    apply Continuous.max
    · exact continuous_norm.comp (AddCircle.continuous_mk' 1 |>.comp (by fun_prop))
    · fun_prop
  · intro b hb
    unfold branch
    simp only []
    rw [circ498 b]
    unfold err
    by_cases h7 : 7 ≤ b
    · rw [gap498_eq b (by omega)]
      have hG : (0 : ℝ) ≤ (G498 b : ℝ) / 991 := by positivity
      have hneg : 1 - 164 * (b : ℝ) / 991 ≤ (G498 b : ℝ) / 991 := by
        have : (7 : ℝ) ≤ b := by exact_mod_cast h7
        linarith
      rw [max_eq_left hneg]
      field_simp
    · interval_cases b
      · rw [gap498_two]; norm_num [G498]
      · rw [gap498_three]; norm_num [G498]
      · rw [gap498_eq 4 (by norm_num)]; norm_num [G498]
      · rw [gap498_eq 5 (by norm_num)]; norm_num [G498]
      · rw [gap498_eq 6 (by norm_num)]; norm_num [G498]
  · intro b hb
    unfold localMinimum
    rw [err498_lt b (b - 6) (by omega) (by omega), err498_lt b (b + 6) (by omega) (by omega)]
    by_cases h10 : 10 ≤ b
    · rw [gap498_eq b (by omega), gap498_eq (b - 6) (by omega), gap498_eq (b + 6) (by omega)]
      by_cases h3 : b < 3000
      · exact fin498 b h3 h10
      · push_neg at h3
        rw [big498 _ _ _ b (by unfold G498; omega) h3]
        have e1 : G498 b = G498 (b % 991) := modh498 _ _ (Nat.mod_mod b 991).symm
        have e2 : G498 (b - 6) = G498 (b % 991 + 985) := modh498 _ _ (by omega)
        have e3 : G498 (b + 6) = G498 (b % 991 + 6) := modh498 _ _ (by omega)
        rw [e1, e2, e3]
        exact table498 (b % 991) (Nat.mod_lt _ (by norm_num))
    · interval_cases b
      · rw [gap498_eq 8 (by norm_num), gap498_eq 14 (by norm_num)]
        simp [G498]
      · rw [gap498_eq 9 (by norm_num), gap498_eq 15 (by norm_num)]
        simp [G498]
