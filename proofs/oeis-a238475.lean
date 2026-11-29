import OMAStatements.S_oeis_a238475
import Mathlib

open OMA.S_oeis_a238475

theorem a238475_c1 (s y : ℕ) : collatz (2 ^ (s + 1) * y) = 2 ^ s * y := by
  unfold collatz
  rw [pow_succ]
  have h : 2 ^ s * 2 * y = 2 * (2 ^ s * y) := by ring
  rw [h, if_pos (by omega)]
  omega

theorem a238475_L1 : ∀ i r y : ℕ, i ≤ r → collatz^[i] (2 ^ r * y) = 2 ^ (r - i) * y := by
  intro i
  induction i with
  | zero => intro r y _; simp
  | succ i ih =>
    intro r y h
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [Function.iterate_succ_apply, a238475_c1, ih s y (by omega)]
    rw [show s + 1 - (i + 1) = s - i by omega]

theorem a238475_ce (y : ℕ) (h : y % 2 = 0) : collatz y = y / 2 := by
  unfold collatz; rw [if_pos h]

theorem a238475_L2 : ∀ r x : ℕ, (∀ i < r, collatz^[i] x % 2 = 0) → x = 2 ^ r * collatz^[r] x := by
  intro r
  induction r with
  | zero => intro x _; simp
  | succ r ih =>
    intro x h
    have h1 := ih x (fun i hi => h i (by omega))
    have h2 := h r (by omega)
    rw [Function.iterate_succ_apply', a238475_ce _ h2]
    conv_lhs => rw [h1]
    rw [pow_succ]
    have : collatz^[r] x = 2 * (collatz^[r] x / 2) := by omega
    conv_lhs => rw [this]
    ring

theorem a238475_odd (m : ℕ) (hm : m % 2 = 1) (j : ℕ) :
    collatz^[j + 1] m = collatz^[j] (3 * m + 1) := by
  rw [Function.iterate_succ_apply]
  unfold collatz
  rw [if_neg (by omega)]

theorem a238475_c (n : ℕ) : ∃ c : ℕ, 2 ^ (2 * n) = 3 * c + 1 := by
  have : 2 ^ (2 * n) % 3 = 1 := by
    rw [pow_mul, Nat.pow_mod]; norm_num
  exact ⟨2 ^ (2 * n) / 3, by omega⟩

theorem a238475_Me (n k c : ℕ) (hc : 2 ^ (2 * n) = 3 * c + 1) :
    Me n k = 2 * (3 * (c : ℤ) + 1) * k - (5 * c + 2) := by
  unfold Me
  have hc' : (2 : ℤ) ^ (2 * n) = 3 * (c : ℤ) + 1 := by exact_mod_cast hc
  rw [pow_succ, hc']
  have : (5 * (3 * (c : ℤ) + 1) + 1) / 3 = 5 * c + 2 := by omega
  rw [this]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a238475.main := by
  intro n hn
  obtain ⟨c, hc⟩ := a238475_c n
  -- backward computation shared by both parts
  have back : ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, (m : ℤ) = Me n k →
      m % 2 = 1 ∧ 3 * m + 1 = 2 ^ (2 * n) * (6 * k - 5) := by
    intro k hk m hm
    rw [a238475_Me n k c hc] at hm
    have h3 : (3 * m + 1 : ℤ) = (3 * c + 1) * (6 * k - 5) := by rw [hm]; ring
    have hcodd : c % 2 = 1 := by
      have : 2 ^ (2 * n) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.1 (dvd_pow_self 2 (by omega))
      omega
    refine ⟨?_, ?_⟩
    · obtain ⟨s, hs⟩ : ∃ s : ℕ, s = c * k := ⟨_, rfl⟩
      have hm2 : (m : ℤ) = 6 * s + 2 * k - 5 * c - 2 := by rw [hm, hs]; push_cast; ring
      omega
    · rw [hc]
      have h6 : ((6 * k - 5 : ℕ) : ℤ) = 6 * k - 5 := by omega
      zify; rw [h6]; linarith
  refine ⟨?_, ?_⟩
  · intro m hm0
    constructor
    · rintro ⟨hm1, hev, hod⟩
      have hev' : ∀ i < 2 * n, collatz^[i] (3 * m + 1) % 2 = 0 := by
        intro i hi
        rw [← a238475_odd m hm1]
        exact hev (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      have hx := a238475_L2 (2 * n) (3 * m + 1) hev'
      rw [← a238475_odd m hm1] at hx
      set t := collatz^[2 * n + 1] m with ht
      rw [hc] at hx
      obtain ⟨s, hs⟩ : ∃ s, s = c * t := ⟨_, rfl⟩
      have hx' : 3 * m + 1 = 3 * s + t := by rw [hx, hs]; ring
      refine ⟨(t + 5) / 6, by omega, ?_⟩
      rw [a238475_Me n _ c hc]
      have ht6 : ((t + 5) / 6 : ℕ) * 6 = t + 5 := by omega
      have ht6' : (((t + 5) / 6 : ℕ) : ℤ) * 6 = t + 5 := by exact_mod_cast ht6
      have hx'' : (3 * m + 1 : ℤ) = (3 * c + 1) * t := by exact_mod_cast hx
      have h3 : 3 * (m : ℤ) = 3 * (2 * (3 * c + 1) * (((t + 5) / 6 : ℕ) : ℤ) - (5 * c + 2)) := by
        linear_combination hx'' - (3 * (c : ℤ) + 1) * ht6'
      linarith
    · rintro ⟨k, hk, hm⟩
      obtain ⟨hm1, h3⟩ := back k hk m hm
      refine ⟨hm1, ?_, ?_⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [a238475_odd m hm1, h3, a238475_L1 i _ _ (by omega)]
        obtain ⟨u, hu⟩ : ∃ u, 2 * n - i = u + 1 := ⟨2 * n - i - 1, by omega⟩
        rw [hu]
        exact Nat.dvd_iff_mod_eq_zero.1 (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _)
      · rw [a238475_odd m hm1, h3, a238475_L1 _ _ _ le_rfl]
        simp only [Nat.sub_self, pow_zero, one_mul]
        omega
  · intro k hk m hm
    obtain ⟨hm1, h3⟩ := back k hk m hm
    rw [a238475_odd m hm1, h3, a238475_L1 _ _ _ le_rfl]
    simp only [Nat.sub_self, pow_zero, one_mul]
    omega
