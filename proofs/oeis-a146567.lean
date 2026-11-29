import OMAStatements.S_oeis_a146567
import Mathlib

open OMA.S_oeis_a146567

def dc (n : ℕ) : ℕ := n.divisors.card

lemma dc_pp (p e : ℕ) (hp : p.Prime) : dc (p ^ e) = e + 1 := by
  simp [dc, Nat.divisors_prime_pow hp]

lemma dc_mul (m n : ℕ) (h : Nat.Coprime m n) : dc (m * n) = dc m * dc n :=
  Nat.Coprime.card_divisors_mul h

lemma pe5 (p : ℕ) (hp : 5 ≤ p) : ∀ e : ℕ, (e + 1) ^ 2 ≤ p ^ e
  | 0 => by simp
  | e + 1 => by
    have ih := pe5 p hp e
    rw [show p ^ (e + 1) = p ^ e * p from pow_succ p e]
    have h1 : (e + 1 + 1) ^ 2 ≤ 5 * (e + 1) ^ 2 := by
      have e1 : (e + 1 + 1) ^ 2 = e ^ 2 + 4 * e + 4 := by ring
      have e2 : (e + 1) ^ 2 = e ^ 2 + 2 * e + 1 := by ring
      omega
    have h2 : p ^ e * 5 ≤ p ^ e * p := Nat.mul_le_mul_left _ hp
    omega

lemma grow (p c K e0 : ℕ) (hp : 5 ≤ p) (h : c * (e0 + 1) ^ 2 ≤ K * p ^ e0) :
    ∀ e, e0 ≤ e → c * (e + 1) ^ 2 ≤ K * p ^ e := by
  intro e he
  induction e, he using Nat.le_induction with
  | base => exact h
  | succ e _ ih =>
    rw [show p ^ (e + 1) = p ^ e * p from pow_succ p e]
    have h4 : c * (e + 1 + 1) ^ 2 ≤ 4 * (c * (e + 1) ^ 2) := by
      have : (e + 1 + 1) ^ 2 ≤ 4 * (e + 1) ^ 2 := by nlinarith
      calc c * (e + 1 + 1) ^ 2 ≤ c * (4 * (e + 1) ^ 2) := Nat.mul_le_mul_left c this
        _ = 4 * (c * (e + 1) ^ 2) := by ring
    calc c * (e + 1 + 1) ^ 2 ≤ 4 * (c * (e + 1) ^ 2) := h4
      _ ≤ 4 * (K * p ^ e) := Nat.mul_le_mul_left 4 ih
      _ ≤ K * (p ^ e * p) := by nlinarith [Nat.zero_le (K * p ^ e)]

def E : Finset ℕ := {1, 5, 7, 11, 25, 35}

lemma classify : ∀ m : ℕ, 0 < m → ¬ 2 ∣ m → ¬ 3 ∣ m → m ∉ E → 3 * dc m ^ 2 ≤ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm h2 h3 hE
  have hm1 : m ≠ 1 := by rintro rfl; exact hE (by decide)
  obtain ⟨p, hp, hpm, hpmin⟩ : ∃ p, p.Prime ∧ p ∣ m ∧ ∀ q, q.Prime → q ∣ m → p ≤ q :=
    ⟨m.minFac, Nat.minFac_prime hm1, Nat.minFac_dvd m,
      fun q hq hqm => Nat.minFac_le_of_dvd hq.two_le hqm⟩
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p) with h | h | h | h
    · subst h; exact absurd hpm h2
    · subst h; exact absurd hpm h3
    · subst h; norm_num at hp
    · exact h
  obtain ⟨e, m', hpm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show m ≠ 0 by omega) p
    (by have := hp.two_le; omega)
  have he : e ≠ 0 := by
    rintro rfl; simp at hpm; exact hpm' hpm
  have hm' : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · subst h; simp at hm
    · exact h
  have hpe : 5 ≤ p ^ e := le_trans hp5 (Nat.le_self_pow he p)
  have hlt : m' < p ^ e * m' := by nlinarith
  have hcop : Nat.Coprime (p ^ e) m' :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm')
  have h2' : ¬ 2 ∣ m' := fun h => h2 (Dvd.dvd.mul_left h _)
  have h3' : ¬ 3 ∣ m' := fun h => h3 (Dvd.dvd.mul_left h _)
  rw [dc_mul _ _ hcop, dc_pp _ _ hp]
  by_cases hE' : m' ∈ E
  · have hdiv : ∀ q, q.Prime → q ∣ m' → p < q := by
      intro q hq hqm
      have := hpmin q hq (Dvd.dvd.mul_left hqm _)
      rcases this.lt_or_eq with h | h
      · exact h
      · subst h; exact absurd hqm hpm'
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at hE'
    rcases hE' with rfl | rfl | rfl | rfl | rfl | rfl
    · -- m = p ^ e
      simp only [mul_one] at hE ⊢
      have hd1 : dc 1 = 1 := by decide
      rw [hd1]
      rcases (by omega : p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨
          13 ≤ p) with h | h | h | h | h | h | h | h | h
      · subst h
        have : e ≠ 1 := by rintro rfl; exact hE (by decide)
        have : e ≠ 2 := by rintro rfl; exact hE (by decide)
        have := grow 5 3 1 3 le_rfl (by norm_num) e (by omega)
        simpa using this
      · subst h; norm_num at hp
      · subst h
        have : e ≠ 1 := by rintro rfl; exact hE (by decide)
        have := grow 7 3 1 2 (by norm_num) (by norm_num) e (by omega)
        simpa using this
      · subst h; norm_num at hp
      · subst h; norm_num at hp
      · subst h; norm_num at hp
      · subst h
        have : e ≠ 1 := by rintro rfl; exact hE (by decide)
        have := grow 11 3 1 2 (by norm_num) (by norm_num) e (by omega)
        simpa using this
      · subst h; norm_num at hp
      · have := grow p 3 1 1 (by omega) (by norm_num; omega) e (by omega)
        simpa using this
    · exact absurd (hdiv 5 (by norm_num) dvd_rfl) (by omega)
    · -- m' = 7, p = 5
      have h7 := hdiv 7 (by norm_num) dvd_rfl
      have hp5' : p = 5 := by
        rcases (by omega : p = 5 ∨ p = 6) with h | h
        · exact h
        · subst h; norm_num at hp
      subst hp5'
      have : e ≠ 1 := by rintro rfl; exact hE (by decide)
      have hd : dc 7 = 2 := by decide
      rw [hd]
      have := grow 5 12 7 2 le_rfl (by norm_num) e (by omega)
      nlinarith
    · -- m' = 11
      have h11 := hdiv 11 (by norm_num) dvd_rfl
      have hd : dc 11 = 2 := by decide
      rw [hd]
      have := grow p 12 11 1 hp5 (by nlinarith) e (by omega)
      nlinarith
    · exact absurd (hdiv 5 (by norm_num) (by norm_num)) (by omega)
    · exact absurd (hdiv 5 (by norm_num) (by norm_num)) (by omega)
  · have := ih m' hlt hm' h2' h3' hE'
    have := pe5 p hp5 e
    nlinarith

lemma g2 : ∀ a, 4 * (a + 1) ^ 2 ≤ 9 * 2 ^ a := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    rcases (by omega : a < 3 ∨ 3 ≤ a) with h | h
    · interval_cases a <;> norm_num
    · obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
      have := ih c (by omega); rw [show 2 ^ (c + 1) = 2 ^ c * 2 from pow_succ 2 c]; nlinarith

lemma g3 : ∀ b, 3 * (b + 1) ^ 2 ≤ 4 * 3 ^ b := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    rcases (by omega : b < 2 ∨ 2 ≤ b) with h | h
    · interval_cases b <;> norm_num
    · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      have := ih c (by omega); rw [show 3 ^ (c + 1) = 3 ^ c * 3 from pow_succ 3 c]; nlinarith

lemma g2' (a : ℕ) (ha : 7 ≤ a) : 2 * (a + 1) ^ 2 ≤ 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih => rw [show 2 ^ (a + 1) = 2 ^ a * 2 from pow_succ 2 a]; nlinarith

lemma g3' (b : ℕ) (hb : 4 ≤ b) : 3 * (b + 1) ^ 2 ≤ 3 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih => rw [show 3 ^ (b + 1) = 3 ^ b * 3 from pow_succ 3 b]; nlinarith

lemma ab_bound (a b : ℕ) (h : 2 ^ a * 3 ^ b < (a + 1) ^ 2 * (b + 1) ^ 2) : a ≤ 6 ∧ b ≤ 3 := by
  have hX : 0 < (a + 1) ^ 2 * (b + 1) ^ 2 := by positivity
  constructor
  · by_contra ha
    have h1 := g2' a (by omega)
    have h2 := g3 b
    nlinarith [Nat.mul_le_mul h1 h2]
  · by_contra hb
    have h1 := g2 a
    have h2 := g3' b (by omega)
    nlinarith [Nat.mul_le_mul h1 h2]

lemma fin_check : ∀ a < 7, ∀ b < 4, ∀ m ∈ E,
    (2 ^ a * (3 ^ b * m) + (a + 1) * ((b + 1) * dc m)) ∣
      2 ^ a * (3 ^ b * m) * ((a + 1) * ((b + 1) * dc m)) →
    2 ^ a * (3 ^ b * m) = 2 ∨ 2 ^ a * (3 ^ b * m) = 12 ∨ 2 ^ a * (3 ^ b * m) = 24 ∨
      2 ^ a * (3 ^ b * m) = 56 ∨ 2 ^ a * (3 ^ b * m) = 60 ∨ 2 ^ a * (3 ^ b * m) = 132 ∨
      2 ^ a * (3 ^ b * m) = 1260 := by
  decide

lemma tau_formula (a b m : ℕ) (h2 : ¬ 2 ∣ 3 ^ b * m) (h3 : ¬ 3 ∣ m) :
    dc (2 ^ a * (3 ^ b * m)) = (a + 1) * ((b + 1) * dc m) := by
  have hc1 : Nat.Coprime (2 ^ a) (3 ^ b * m) :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2)
  have hc2 : Nat.Coprime (3 ^ b) m :=
    Nat.Coprime.pow_left b ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3)
  rw [dc_mul _ _ hc1, dc_mul _ _ hc2, dc_pp _ _ Nat.prime_two, dc_pp _ _ Nat.prime_three]

lemma rev (k a b m : ℕ) (hk : k = 2 ^ a * (3 ^ b * m)) (h2 : ¬ 2 ∣ 3 ^ b * m) (h3 : ¬ 3 ∣ m)
    (hpos : 0 < k) (h : (k + (a + 1) * ((b + 1) * dc m)) ∣ k * ((a + 1) * ((b + 1) * dc m))) :
    IsTerm k := by
  refine ⟨hpos, ?_⟩
  change (k + dc k) ∣ k * dc k
  rw [hk, tau_formula a b m h2 h3]
  rw [hk] at h
  exact h

lemma dcE : ∀ m ∈ E, dc m ^ 2 ≤ m ∧ 1 ≤ dc m := by decide

theorem OMA.solution : type_of% @OMA.S_oeis_a146567.main := by
  ext k
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hk, hdvd⟩
    change (k + dc k) ∣ k * dc k at hdvd
    have ht1 : 1 ≤ dc k := Finset.card_pos.2 ⟨1, by simp; omega⟩
    have hsq : k + dc k ≤ dc k ^ 2 := by
      have h1 : (k + dc k) ∣ k * dc k + dc k ^ 2 := ⟨dc k, by ring⟩
      exact Nat.le_of_dvd (by positivity) ((Nat.dvd_add_right hdvd).1 h1)
    obtain ⟨a, k1, h2, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show k ≠ 0 by omega) 2
      (by norm_num)
    have hk1 : k1 ≠ 0 := by rintro rfl; simp at hk
    obtain ⟨b, m, h3, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk1 3 (by norm_num)
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at hk1
      · exact h
    have h2m : ¬ 2 ∣ m := fun h => h2 (Dvd.dvd.mul_left h _)
    have hc1 : Nat.Coprime (2 ^ a) (3 ^ b * m) :=
      Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2)
    have hc2 : Nat.Coprime (3 ^ b) m :=
      Nat.Coprime.pow_left b ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3)
    have htau : dc (2 ^ a * (3 ^ b * m)) = (a + 1) * ((b + 1) * dc m) := by
      rw [dc_mul _ _ hc1, dc_mul _ _ hc2, dc_pp _ _ Nat.prime_two, dc_pp _ _ Nat.prime_three]
    rw [htau] at hsq hdvd
    have hmE : m ∈ E := by
      by_contra hmE
      have hcl := classify m hm h2m h3 hmE
      have hga := g2 a
      have hgb := g3 b
      have hd1 : 1 ≤ dc m := Finset.card_pos.2 ⟨1, by simp; omega⟩
      have hA : 0 < 2 ^ a * 3 ^ b := by positivity
      nlinarith [Nat.mul_le_mul hga hgb, Nat.mul_le_mul_left (2 ^ a * 3 ^ b) hcl]
    obtain ⟨hdE, hd1⟩ := dcE m hmE
    have hab : 2 ^ a * 3 ^ b < (a + 1) ^ 2 * (b + 1) ^ 2 := by
      by_contra hc
      push_neg at hc
      nlinarith [Nat.mul_le_mul hc hdE]
    obtain ⟨ha, hb⟩ := ab_bound a b hab
    exact fin_check a (by omega) b (by omega) m hmE hdvd
  · have d1 : dc 1 = 1 := by decide
    have d5 : dc 5 = 2 := by decide
    have d7 : dc 7 = 2 := by decide
    have d11 : dc 11 = 2 := by decide
    have d35 : dc 35 = 4 := by decide
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact rev 2 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [d1])
    · exact rev 12 2 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [d1])
    · exact rev 24 3 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [d1])
    · exact rev 56 3 0 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [d7])
    · exact rev 60 2 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [d5])
    · exact rev 132 2 1 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [d11])
    · exact rev 1260 2 2 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [d35])
