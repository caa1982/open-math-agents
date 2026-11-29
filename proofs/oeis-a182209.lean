import OMAStatements.S_oeis_a182209
import Mathlib

open OMA.S_oeis_a182209

theorem a182209_xd (x y : ℕ) : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
  conv_lhs => rw [← Nat.bit_decide_mod_two_eq_one_shiftRight_one x,
    ← Nat.bit_decide_mod_two_eq_one_shiftRight_one y]
  rw [Nat.xor_bit, Nat.bit_div_two, Nat.shiftRight_one, Nat.shiftRight_one]

theorem a182209_ps (x : ℕ) : (Nat.digits 2 x).sum = x % 2 + (Nat.digits 2 (x / 2)).sum := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · rw [Nat.digits_def' (by norm_num) hx, List.sum_cons]

theorem a182209_step (m n : ℕ) : D m n = (m + n) % 2 + D (m / 2) (n / 2) := by
  unfold D
  rw [a182209_ps, a182209_xd, Nat.xor_mod_two_eq]

theorem a182209_self (x : ℕ) : D x x = 0 := by
  unfold D; simp

theorem a182209_eq : ∀ s A B : ℕ, A + B = s → D A B = 0 → A = B := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro A B hs h
    rw [a182209_step] at h
    rcases Nat.eq_zero_or_pos (A + B) with h0 | h0
    · omega
    have h1 := ih (A / 2 + B / 2) (by omega) (A / 2) (B / 2) rfl (by omega)
    omega

def a182209_L (m n : ℕ) : ℕ :=
  (m + n) % 2 + (m / 2 + n / 2) % 2 + (m / 4 + n / 4) % 2 + (m / 8 + n / 8) % 2 +
    (m / 16 + n / 16) % 2

theorem a182209_exp (m n : ℕ) : D m n = a182209_L m n + D (m / 32) (n / 32) := by
  rw [a182209_step, a182209_step (m / 2), a182209_step (m / 2 / 2), a182209_step (m / 2 / 2 / 2),
    a182209_step (m / 2 / 2 / 2 / 2)]
  have e1 : m / 2 / 2 = m / 4 := by omega
  have e2 : n / 2 / 2 = n / 4 := by omega
  have e3 : m / 4 / 2 = m / 8 := by omega
  have e4 : n / 4 / 2 = n / 8 := by omega
  have e5 : m / 8 / 2 = m / 16 := by omega
  have e6 : n / 8 / 2 = n / 16 := by omega
  have e7 : m / 16 / 2 = m / 32 := by omega
  have e8 : n / 16 / 2 = n / 32 := by omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  unfold a182209_L
  ring

theorem a182209_dv (A a k j : ℕ) (hk : 0 < k) (h : 32 = k * j) :
    (32 * A + a) / k = a / k + 2 * (j / 2 * A) + j % 2 * A := by
  rw [show 32 * A + a = a + k * (j * A) by rw [h]; ring, Nat.add_mul_div_left _ _ hk]
  conv_lhs => rw [← Nat.div_add_mod j 2]
  ring

theorem a182209_md (x y u v A B : ℕ) : (x + 2 * u + 0 * A + (y + 2 * v + 0 * B)) % 2 = (x + y) % 2 := by
  rw [show x + 2 * u + 0 * A + (y + 2 * v + 0 * B) = x + y + 2 * (u + v) by ring,
    Nat.add_mul_mod_self_left]

theorem a182209_L32 (A B a b : ℕ) :
    a182209_L (32 * A + a) (32 * B + b) = a182209_L a b := by
  unfold a182209_L
  rw [a182209_dv A a 2 16 (by norm_num) (by norm_num), a182209_dv B b 2 16 (by norm_num) (by norm_num),
    a182209_dv A a 4 8 (by norm_num) (by norm_num), a182209_dv B b 4 8 (by norm_num) (by norm_num),
    a182209_dv A a 8 4 (by norm_num) (by norm_num), a182209_dv B b 8 4 (by norm_num) (by norm_num),
    a182209_dv A a 16 2 (by norm_num) (by norm_num), a182209_dv B b 16 2 (by norm_num) (by norm_num)]
  simp only [Nat.reduceDiv, Nat.reduceMod, a182209_md]
  rw [show 32 * A + a + (32 * B + b) = a + b + 2 * (16 * A + 16 * B) by ring,
    Nat.add_mul_mod_self_left]

theorem a182209_D32 (A a b : ℕ) (ha : a < 32) (hb : b < 32) :
    D (32 * A + a) (32 * A + b) = a182209_L a b := by
  rw [a182209_exp, a182209_L32]
  have h1 : (32 * A + a) / 32 = A := by omega
  have h2 : (32 * A + b) / 32 = A := by omega
  rw [h1, h2, a182209_self, Nat.add_zero]

theorem a182209_badtab : ∀ b < 32, b % 2 = 0 ∨ b = 1 ∨ ∃ a < b,
    (a182209_L a b = 2 ∨ a182209_L a b = 3) ∧ ∀ c < b, a < c → a182209_L a c ≠ a182209_L a b := by
  decide +kernel

theorem a182209_goodtab : ∀ r < 32,
    (a182209_L r 1 ≤ 1 → ∃ r' < 32, r < r' ∧ a182209_L r r' = 2) ∧
    (a182209_L r 1 ≤ 2 → ∃ r' < 32, r < r' ∧ a182209_L r r' = 3) := by
  decide +kernel

theorem a182209_bad (q b : ℕ) (hb : b < 32) (hodd : b % 2 = 1) (h1 : b ≠ 1) :
    ¬ S 3 (32 * q + b) := by
  intro hS
  obtain h | h | ⟨a, hab, h23, hno⟩ := a182209_badtab b hb
  · omega
  · exact h1 h
  have hD := a182209_D32 q a b (by omega) hb
  obtain ⟨h, hh1, hh2, hh3⟩ := hS (32 * q + a) (by omega) (by omega) (by omega)
  obtain ⟨c, rfl⟩ : ∃ c, h = 32 * q + c := ⟨h - 32 * q, by omega⟩
  rw [a182209_D32 _ _ _ (by omega) (by omega), hD] at hh3
  exact hno c (by omega) (by omega) hh3

theorem a182209_good (q m : ℕ) (hm : m < 32 * q + 1) (d : ℕ) (hd : d = 2 ∨ d = 3)
    (hD : D m (32 * q + 1) = d) : ∃ h, m < h ∧ h < 32 * q + 1 ∧ D m h = d := by
  have hE := a182209_exp m (32 * q + 1)
  have hn8 : (32 * q + 1) / 32 = q := by omega
  rw [hn8] at hE
  obtain ⟨A, r, hr, rfl⟩ : ∃ A r, r < 32 ∧ m = 32 * A + r := ⟨m / 32, m % 32, by omega, by omega⟩
  have hA : (32 * A + r) / 32 = A := by omega
  rw [hA, a182209_L32] at hE
  have hAq : A ≠ q := by
    intro e
    subst e
    have hr0 : r = 0 := by omega
    subst hr0
    rw [a182209_self] at hE
    have : a182209_L 0 1 = 1 := by decide
    omega
  have hpos : 1 ≤ D A q := by
    by_contra h0
    exact hAq (a182209_eq _ _ _ rfl (by omega))
  have hlt : A < q := by omega
  have tab := a182209_goodtab r hr
  rcases hd with rfl | rfl
  · obtain ⟨r', hr', h1, h2⟩ := tab.1 (by omega)
    exact ⟨32 * A + r', by omega, by omega, by rw [a182209_D32 _ _ _ hr hr', h2]⟩
  · obtain ⟨r', hr', h1, h2⟩ := tab.2 (by omega)
    exact ⟨32 * A + r', by omega, by omega, by rw [a182209_D32 _ _ _ hr hr', h2]⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a182209.main := by
  intro n hodd h3
  rw [show (2 : ℕ) ^ (2 * 3 - 1) = 32 by norm_num]
  obtain ⟨q, b, hb, rfl⟩ : ∃ q b, b < 32 ∧ n = 32 * q + b := ⟨n / 32, n % 32, by omega, by omega⟩
  obtain ⟨r, hr⟩ := hodd
  constructor
  · intro hS
    by_cases hb1 : b = 1
    · subst hb1; exact ⟨q, by ring⟩
    · exact absurd hS (a182209_bad q b hb (by omega) hb1)
  · rintro ⟨t, ht⟩
    have hb1 : b = 1 := by omega
    have hqt : q = t := by omega
    subst hb1 hqt
    intro m hm hD1 hD2
    have hd : D m (32 * q + 1) = 2 ∨ D m (32 * q + 1) = 3 := by omega
    exact a182209_good q m hm _ hd rfl
