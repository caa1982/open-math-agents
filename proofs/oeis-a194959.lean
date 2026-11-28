import OMAStatements.S_oeis_a194959
import Mathlib

open OMA.S_oeis_a194959

def Od (n : ℕ) : List ℕ := (List.range ((n + 1) / 2)).map (fun i => 2 * i + 1)
def Ev (n : ℕ) : List ℕ := (List.range (n / 2)).reverse.map (fun i => 2 * i + 2)

theorem ins_app (l1 l2 : List ℕ) (x : ℕ) : (l1 ++ l2).insertIdx l1.length x = l1 ++ x :: l2 := by
  induction l1 with
  | nil => simp
  | cons a l ih => simp [List.insertIdx_succ_cons, ih]

theorem g_eq (n : ℕ) : g n = Od n ++ Ev n := by
  induction n with
  | zero => simp [g, Od, Ev]
  | succ n ih =>
    rw [g, ih, p, show (n + 1) / 2 + 1 - 1 = (Od n).length by simp [Od], ins_app]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : (m + m + 1 + 1) / 2 = m + 1 := by omega
      have h2 : (m + m + 1) / 2 = m := by omega
      have h3 : (m + m + 1) / 2 = (m + m) / 2 := by omega
      simp only [Od, Ev, h1, h2, List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append]
      rw [show (m + m) / 2 = m by omega]
      congr 2
      omega
    · have h1 : (2 * m + 1 + 1 + 1) / 2 = (2 * m + 1 + 1) / 2 := by omega
      have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have h3 : (2 * m + 1) / 2 = m := by omega
      simp only [Od, Ev, h1, h2, h3, List.range_succ, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.map_append, List.map_cons, List.map_nil,
        List.singleton_append]

theorem g_len (n : ℕ) : (g n).length = n := by
  rw [g_eq]; simp [Od, Ev]; omega

def R (N : ℕ) : List ℕ := ((List.range N).map fun i => g (i + 1)).flatten

theorem R_succ (N : ℕ) : R (N + 1) = R N ++ g (N + 1) := by
  simp [R, List.range_succ]

theorem R_len (N : ℕ) : 2 * (R N).length = N * (N + 1) := by
  induction N with
  | zero => simp [R]
  | succ N ih => rw [R_succ, List.length_append, g_len]; ring_nf; ring_nf at ih; omega

theorem R_prefix (n N : ℕ) (h : n ≤ N) : ∃ T, R N = R n ++ T := by
  induction N with
  | zero => exact ⟨[], by simp [show n = 0 by omega]⟩
  | succ N ih =>
    rcases (by omega : n = N + 1 ∨ n ≤ N) with h1 | h1
    · exact ⟨[], by simp [h1]⟩
    · obtain ⟨T, hT⟩ := ih h1
      exact ⟨T ++ g (N + 1), by rw [R_succ, hT, List.append_assoc]⟩

theorem a_row (m k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ m + 1) :
    a (m * (m + 1) / 2 + k) = (g (m + 1)).getD (k - 1) 0 := by
  set S := m * (m + 1) / 2 with hSdef
  have hS : 2 * S = m * (m + 1) := by
    have : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
    omega
  have hSm : m ≤ S := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · omega
    · nlinarith
  have hR : (R m).length = S := by have := R_len m; omega
  have hR1 : (R (m + 1)).length = S + (m + 1) := by
    rw [R_succ, List.length_append, g_len, hR]
  obtain ⟨T, hT⟩ := R_prefix (m + 1) (S + k) (by omega)
  unfold a
  change (R (S + k)).getD _ 0 = _
  rw [hT, List.getD_append _ _ _ _ (by omega), R_succ,
    List.getD_append_right _ _ _ _ (by omega), hR]
  congr 1
  omega

theorem val_eq (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (g n).getD (n - k) 0 = if 2 * k ≤ n then 2 * k else 2 * (n - k) + 1 := by
  rw [g_eq]
  split_ifs with h
  · rw [List.getD_append_right _ _ _ _ (by simp [Od]; omega)]
    simp only [Ev, Od, List.length_map, List.length_range]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
    omega
  · rw [List.getD_append _ _ _ _ (by simp [Od]; omega)]
    simp only [Od]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp

theorem pow2_sum (n : ℕ) (hn : 1 ≤ n) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k * pow2 k = ∑ e ∈ Finset.range (Nat.log 2 n + 1), f (2 ^ e) := by
  have hset : (Finset.Icc 1 n).filter (fun k => 2 ^ Nat.log 2 k = k) =
      (Finset.range (Nat.log 2 n + 1)).image (fun e => 2 ^ e) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨Nat.log 2 k, by have := Nat.log_mono_right (b := 2) h2; omega, h3⟩
    · rintro ⟨e, he, rfl⟩
      refine ⟨⟨Nat.one_le_two_pow, ?_⟩, by rw [Nat.log_pow (by norm_num)]⟩
      calc 2 ^ e ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ n := Nat.pow_log_le_self 2 (by omega)
  have : ∑ k ∈ Finset.Icc 1 n, f k * pow2 k = ∑ k ∈ (Finset.Icc 1 n).filter (fun k => 2 ^ Nat.log 2 k = k), f k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold pow2
    split_ifs <;> simp
  rw [this, hset, Finset.sum_image]
  intro x _ y _ hxy
  exact Nat.pow_right_injective le_rfl hxy

theorem OMA.solution : type_of% @OMA.S_oeis_a194959.main := by
  intro n hn
  have hA : ∀ k ∈ Finset.Icc 1 n, A k (n + 1 - k) = if 2 * k ≤ n then 2 * k else 2 * (n - k) + 1 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    unfold A
    rw [show k + (n + 1 - k) - 1 = n by omega, show k + (n + 1 - k) - 2 = n - 1 by omega,
      show n * (n - 1) / 2 = (n - 1) * (n - 1 + 1) / 2 by rw [show n - 1 + 1 = n by omega, mul_comm],
      a_row (n - 1) (n + 1 - k) (by omega) (by omega), show n - 1 + 1 = n by omega,
      show n + 1 - k - 1 = n - k by omega,
      val_eq n k hk.1 hk.2]
  rw [Finset.sum_congr rfl (fun k hk => by rw [hA k hk]), pow2_sum n hn]
  set L := Nat.log 2 n with hL
  have hKle : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hKgt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  rw [Finset.sum_range_succ, if_neg (by rw [pow_succ] at hKgt; omega)]
  have hlow : ∀ e ∈ Finset.range L, (if 2 * 2 ^ e ≤ n then 2 * 2 ^ e else 2 * (n - 2 ^ e) + 1) = 2 * 2 ^ e := by
    intro e he
    rw [Finset.mem_range] at he
    rw [if_pos]
    calc 2 * 2 ^ e = 2 ^ (e + 1) := by ring
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) he
      _ ≤ n := hKle
  rw [Finset.sum_congr rfl hlow, ← Finset.mul_sum, Nat.geomSum_eq le_rfl]
  have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  omega
