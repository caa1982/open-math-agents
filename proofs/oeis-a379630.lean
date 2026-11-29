import OMAStatements.S_oeis_a379630
import Mathlib

open OMA.S_oeis_a379630

theorem a379_T (k : ℕ) : k * (k + 1) / 2 * 2 = k * k + k := by
  rw [Nat.div_two_mul_two_of_even (Nat.even_mul_succ_self k)]; ring

theorem a379_G (k : ℕ) : (∑ i ∈ Finset.range k, i) * 2 + k = k * k := by
  rw [Finset.sum_range_id_mul_two]
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]; ring

theorem a379_sum (s k : ℕ) : ∑ i ∈ Finset.range k, (s + i) = k * s + ∑ i ∈ Finset.range k, i := by
  rw [Finset.sum_add_distrib]; simp

theorem a379_P (n k : ℕ) : A237048 n k = 1 ↔ ∃ q, n = k * q + k * (k + 1) / 2 := by
  unfold A237048
  constructor
  · intro h
    split_ifs at h with h1
    · obtain ⟨h2, q, hq⟩ := h1
      exact ⟨q, by omega⟩
  · rintro ⟨q, hq⟩
    rw [if_pos]
    exact ⟨by omega, q, by omega⟩

theorem a379_q (n k q : ℕ) (hk : 1 ≤ k) (hq : n = k * q + k * (k + 1) / 2) :
    (n - k * (k + 1) / 2) / k = q := by
  rw [show n - k * (k + 1) / 2 = k * q by omega]
  exact Nat.mul_div_cancel_left q (by omega)

theorem a379_sumeq (n k s : ℕ) (_hk : 1 ≤ k) :
    ∑ i ∈ Finset.range k, (s + 1 + i) = n ↔ n = k * s + k * (k + 1) / 2 := by
  rw [a379_sum]
  have h1 := a379_T k
  have h2 := a379_G k
  have h3 : k * (s + 1) = k * s + k := by ring
  omega

theorem a379_find {l : List ℕ} {p : ℕ → Bool} {x : ℕ} (hx : x ∈ l) (hp : p x)
    (hu : ∀ y ∈ l, p y → y = x) : l.find? p = some x := by
  cases h : l.find? p with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd hp (h x hx)
  | some y =>
    rw [hu y (List.mem_of_find?_eq_some h) (List.find?_some h)]

theorem a379_sp (n k : ℕ) (hk : 1 ≤ k) :
    smallestPart n k =
      if A237048 n k = 1 then some ((n - k * (k + 1) / 2) / k + 1) else none := by
  unfold smallestPart
  split_ifs with hP
  · obtain ⟨q, hq⟩ := (a379_P n k).1 hP
    rw [a379_q n k q hk hq]
    apply a379_find
    · rw [List.mem_range'_1]
      constructor
      · omega
      · have : q ≤ k * q := Nat.le_mul_of_pos_left q (by omega)
        have : 1 ≤ k * (k + 1) / 2 := by have := a379_T k; nlinarith
        omega
    · simp only [decide_eq_true_eq]
      exact (a379_sumeq n k q hk).2 hq
    · intro y hym hy
      simp only [decide_eq_true_eq] at hy
      rw [List.mem_range'_1] at hym
      obtain ⟨s, rfl⟩ : ∃ s, y = s + 1 := ⟨y - 1, by omega⟩
      have := (a379_sumeq n k s hk).1 hy
      have : k * s = k * q := by omega
      have : s = q := Nat.eq_of_mul_eq_mul_left (by omega) this
      omega
  · rw [List.find?_eq_none]
    intro y hy hy'
    simp only [decide_eq_true_eq] at hy'
    rw [List.mem_range'_1] at hy
    obtain ⟨s, rfl⟩ : ∃ s, y = s + 1 := ⟨y - 1, by omega⟩
    exact hP ((a379_P n k).2 ⟨s, (a379_sumeq n k s hk).1 hy'⟩)

theorem a379_fm (p : ℕ → Bool) (f : ℕ → ℕ) : ∀ l : List ℕ,
    (l.filterMap (fun k => if p k then some (k, f k) else none)).map Prod.snd =
      (l.filter p).map f := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    cases p a <;> simp [ih]

theorem a379_fml (p : ℕ → Bool) (f : ℕ → ℕ) : ∀ l : List ℕ,
    (l.filterMap (fun k => if p k then some (k, f k) else none)).length = (l.filter p).length := by
  intro l
  rw [← List.length_map (f := Prod.snd), a379_fm, List.length_map]

def a379_spf (n k : ℕ) : ℕ := (n - k * (k + 1) / 2) / k + 1

theorem a379_parts (n : ℕ) : parts n =
    (List.range' 1 n).filterMap
      (fun k => if decide (A237048 n k = 1) then some (k, a379_spf n k) else none) := by
  unfold parts
  apply List.filterMap_congr
  intro k hk
  rw [List.mem_range'_1] at hk
  rw [a379_sp n k (by omega)]
  unfold a379_spf
  split_ifs <;> simp_all

theorem a379_A003056 (n : ℕ) : A003056 n ≤ n := Nat.findGreatest_le n

theorem a379_filt (n : ℕ) : (List.range' 1 n).filter (fun k => decide (A237048 n k = 1)) =
    A341970row n := by
  unfold A341970row
  have ha := a379_A003056 n
  rw [show n = A003056 n + (n - A003056 n) by omega, ← List.range'_append, List.filter_append]
  rw [show A003056 n + (n - A003056 n) = n by omega]
  convert List.append_nil _
  rw [List.filter_eq_nil_iff]
  intro k hk
  rw [List.mem_range'_1] at hk
  simp only [decide_eq_true_eq]
  intro hP
  obtain ⟨q, hq⟩ := (a379_P n k).1 hP
  have := Nat.findGreatest_is_greatest (P := fun k => k * (k + 1) / 2 ≤ n) (n := n) (k := k)
    (by unfold A003056 at hk; omega) (by omega)
  exact this (by omega)

theorem a379_abs (n k : ℕ) (hk : 1 ≤ k) (hP : A237048 n k = 1) :
    ((-1 : ℤ) ^ (k + 1) * A235791 n k).natAbs = a379_spf n k := by
  obtain ⟨q, hq⟩ := (a379_P n k).1 hP
  unfold a379_spf
  rw [a379_q n k q hk hq, Int.natAbs_mul, Int.natAbs_pow]
  simp only [Int.reduceNeg, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
  have hA : A235791 n k = (q : ℤ) + 1 := by
    unfold A235791
    rw [Int.ceil_eq_iff]
    have hT := a379_T k
    have hn : (n : ℚ) * 2 = (k : ℚ) * q * 2 + k * k + k := by
      have : n * 2 = k * q * 2 + k * k + k := by omega
      exact_mod_cast this
    have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
    have hr : ((n : ℚ) + 1) / k - ((k : ℚ) + 1) / 2 = q + 1 / k := by
      field_simp
      linarith
    rw [hr]
    push_cast
    constructor
    · have : (0 : ℚ) < 1 / k := by positivity
      linarith
    · have : 1 / (k : ℚ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hk'
      linarith
  rw [hA]
  omega

/-- The odd divisor attached to a valid number of parts `k`. -/
def a379_od (n k : ℕ) : ℕ := if k % 2 = 1 then k else 2 * ((n - k * (k + 1) / 2) / k) + k + 1

theorem a379_card (n : ℕ) (hn : 1 ≤ n) :
    ((List.range' 1 n).filter (fun k => decide (A237048 n k = 1))).length = A001227 n := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_range').filter _)]
  unfold A001227
  apply Finset.card_bij (fun k _ => a379_od n k)
  · intro k hk
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at hk
    obtain ⟨⟨hk1, hk2⟩, hP⟩ := hk
    obtain ⟨q, hq⟩ := (a379_P n k).1 hP
    have hT := a379_T k
    simp only [Finset.mem_filter, Nat.mem_divisors]
    unfold a379_od
    rw [a379_q n k q hk1 hq]
    split_ifs with hodd
    · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
      refine ⟨⟨⟨q + j + 1, ?_⟩, by omega⟩, ⟨j, rfl⟩⟩
      have : (2 * j + 1) * (2 * j + 1 + 1) / 2 = (2 * j + 1) * (j + 1) := by
        rw [show (2 * j + 1) * (2 * j + 1 + 1) = (2 * j + 1) * (j + 1) * 2 by ring]; simp
      rw [hq, this]; ring
    · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
      refine ⟨⟨⟨j, ?_⟩, by omega⟩, ⟨q + j, by ring⟩⟩
      have : 2 * j * (2 * j + 1) / 2 = j * (2 * j + 1) := by
        rw [show 2 * j * (2 * j + 1) = j * (2 * j + 1) * 2 by ring]; simp
      rw [hq, this]; ring
  · intro k hk k' hk' he
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at hk hk'
    obtain ⟨⟨hk1, hk2⟩, hP⟩ := hk
    obtain ⟨⟨hk1', hk2'⟩, hP'⟩ := hk'
    obtain ⟨q, hq⟩ := (a379_P n k).1 hP
    obtain ⟨q', hq'⟩ := (a379_P n k').1 hP'
    unfold a379_od at he
    rw [a379_q n k q hk1 hq, a379_q n k' q' hk1' hq'] at he
    have e1 : ∀ j, (2 * j + 1) * (2 * j + 1 + 1) / 2 = (2 * j + 1) * (j + 1) := by
      intro j; rw [show (2 * j + 1) * (2 * j + 1 + 1) = (2 * j + 1) * (j + 1) * 2 by ring]; simp
    have e2 : ∀ j, 2 * j * (2 * j + 1) / 2 = j * (2 * j + 1) := by
      intro j; rw [show 2 * j * (2 * j + 1) = j * (2 * j + 1) * 2 by ring]; simp
    split_ifs at he with h1 h2 h2
    · exact he
    · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', k' = 2 * j' := ⟨k' / 2, by omega⟩
      rw [e1] at hq; rw [e2] at hq'
      have h3 : n = (2 * j + 1) * (q + j + 1) := by rw [hq]; ring
      have h4 : n = (2 * q' + 2 * j' + 1) * j' := by rw [hq']; ring
      rw [← he] at h4
      have := Nat.eq_of_mul_eq_mul_left (by omega) (h3.symm.trans h4)
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', k' = 2 * j' + 1 := ⟨k' / 2, by omega⟩
      rw [e2] at hq; rw [e1] at hq'
      have h3 : n = (2 * j' + 1) * (q' + j' + 1) := by rw [hq']; ring
      have h4 : n = (2 * q + 2 * j + 1) * j := by rw [hq]; ring
      rw [he] at h4
      have := Nat.eq_of_mul_eq_mul_left (by omega) (h3.symm.trans h4)
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', k' = 2 * j' := ⟨k' / 2, by omega⟩
      rw [e2] at hq hq'
      have hd : 2 * q + 2 * j + 1 = 2 * q' + 2 * j' + 1 := by omega
      have h3 : n = (2 * q + 2 * j + 1) * j := by rw [hq]; ring
      have h4 : n = (2 * q' + 2 * j' + 1) * j' := by rw [hq']; ring
      rw [← hd] at h4
      have := Nat.eq_of_mul_eq_mul_left (by omega) (h3.symm.trans h4)
      omega
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨⟨m, hm⟩, -⟩, ⟨i, rfl⟩⟩ := hd
    have hm1 : 1 ≤ m := by rcases m with _ | m; · simp at hm; omega
                           · omega
    have e1 : (2 * i + 1) * (2 * i + 1 + 1) / 2 = (2 * i + 1) * (i + 1) := by
      rw [show (2 * i + 1) * (2 * i + 1 + 1) = (2 * i + 1) * (i + 1) * 2 by ring]; simp
    by_cases hc : i + 1 ≤ m
    · refine ⟨2 * i + 1, ?_, ?_⟩
      · simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
        refine ⟨⟨by omega, ?_⟩, (a379_P n _).2 ⟨m - (i + 1), ?_⟩⟩
        · have : 2 * i + 1 ≤ (2 * i + 1) * m := Nat.le_mul_of_pos_right _ (by omega)
          omega
        · rw [e1, hm, ← Nat.mul_add]; congr 1; omega
      · unfold a379_od; simp
    · obtain ⟨r, hr⟩ : ∃ r, i = m + r := ⟨i - m, by omega⟩
      have e2 : 2 * m * (2 * m + 1) / 2 = m * (2 * m + 1) := by
        rw [show 2 * m * (2 * m + 1) = m * (2 * m + 1) * 2 by ring]; simp
      have hq : n = 2 * m * r + 2 * m * (2 * m + 1) / 2 := by rw [e2, hm, hr]; ring
      refine ⟨2 * m, ?_, ?_⟩
      · simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
        refine ⟨⟨by omega, ?_⟩, (a379_P n _).2 ⟨r, hq⟩⟩
        have : 2 * m ≤ n := by rw [hm]; nlinarith
        omega
      · unfold a379_od
        rw [a379_q n _ r (by omega) hq]
        rw [if_neg (by omega)]
        omega

theorem OMA.solution : type_of% @OMA.S_oeis_a379630.main := by
  intro n hn
  have hlen := a379_card n hn
  have h1 : (parts n).map Prod.snd = (A341971row n).map Int.natAbs := by
    rw [a379_parts, a379_fm, a379_filt]
    unfold A341971row
    rw [List.map_map]
    apply List.map_congr_left
    intro k hk
    unfold A341970row at hk
    rw [List.mem_filter, List.mem_range'_1] at hk
    simp only [decide_eq_true_eq] at hk
    exact (a379_abs n k (by omega) hk.2).symm
  have h2 : ((parts n).map Prod.snd).length = A001227 n := by
    rw [List.length_map, a379_parts, a379_fml, hlen]
  unfold row
  rw [List.take_left' h2, h1]
