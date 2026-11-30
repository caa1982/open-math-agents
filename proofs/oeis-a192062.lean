import OMAStatements.S_oeis_a192062
import Mathlib

open OMA.S_oeis_a192062

def hbM (j : ℕ) : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; j, j + 1]

theorem hbM_e (j : ℕ) : hbM j 0 0 = 1 ∧ hbM j 0 1 = 1 ∧ hbM j 1 0 = j ∧ hbM j 1 1 = j + 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem hb_tP (j : ℕ) : ∀ m, tPair j m = ((hbM j ^ m) 0 1, (hbM j ^ m) 1 1) := by
  intro m
  obtain ⟨e00, e01, e10, e11⟩ := hbM_e j
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      e00, e01, e10, e11]
    simp only [tPair, ih]
    refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem hb_aP (j : ℕ) : ∀ m, aPair j m =
    (2 * (hbM j ^ m) 0 0 + (hbM j ^ m) 1 0, 2 * (hbM j ^ m) 0 1 + (hbM j ^ m) 1 1) := by
  intro m
  obtain ⟨e00, e01, e10, e11⟩ := hbM_e j
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, e00, e01, e10, e11]
    simp only [aPair, ih]
    refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem hb_inv (j : ℕ) : ∀ m, (hbM j ^ m) 1 0 = j * (hbM j ^ m) 0 1 ∧
    (hbM j ^ m) 1 1 = (hbM j ^ m) 0 0 + (hbM j ^ m) 1 0 := by
  intro m
  obtain ⟨e00, e01, e10, e11⟩ := hbM_e j
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, e00, e01, e10, e11]
    obtain ⟨h1, h2⟩ := ih
    rw [h2, h1]
    constructor <;> ring

theorem hb_Te (n j : ℕ) : T (2 * n) j = (hbM j ^ n) 0 1 := by
  rw [T, if_pos (by omega), show 2 * n / 2 = n by omega, hb_tP]

theorem hb_To (n j : ℕ) : T (2 * n + 1) j = (hbM j ^ n) 1 1 := by
  rw [T, if_neg (by omega), show (2 * n + 1) / 2 = n by omega, hb_tP]

theorem hb_Ae (n j : ℕ) : A (2 * n) j = 2 * (hbM j ^ n) 0 0 + (hbM j ^ n) 1 0 := by
  rw [A, if_pos (by omega), show 2 * n / 2 = n by omega, hb_aP]

theorem hb_Ao (n j : ℕ) : A (2 * n + 1) j = 2 * (hbM j ^ n) 0 1 + (hbM j ^ n) 1 1 := by
  rw [A, if_neg (by omega), show (2 * n + 1) / 2 = n by omega, hb_aP]

theorem hb_part1 (n j : ℕ) : T (2 * n) j = A n j * T n j := by
  rw [hb_Te]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [hb_Ae, hb_Te, pow_mul', sq, Matrix.mul_apply, Fin.sum_univ_two]
    obtain ⟨h1, h2⟩ := hb_inv j m
    rw [h2, h1]; ring
  · rw [hb_Ao, hb_To, show 2 * m + 1 = m + (m + 1) by ring, pow_add, Matrix.mul_apply,
      Fin.sum_univ_two, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    obtain ⟨e00, e01, e10, e11⟩ := hbM_e j
    rw [e01, e11]
    obtain ⟨h1, h2⟩ := hb_inv j m
    rw [h2, h1]; ring

theorem hb_Te' (n j : ℕ) : T (2 * n) j = (tPair j n).1 := by
  rw [T, if_pos (by omega), show 2 * n / 2 = n by omega]

theorem hb_To' (n j : ℕ) : T (2 * n + 1) j = (tPair j n).2 := by
  rw [T, if_neg (by omega), show (2 * n + 1) / 2 = n by omega]

theorem hb_cas (j : ℕ) : ∀ i, ((tPair j i).2 : ℤ) ^ 2 =
    j * (tPair j i).1 * ((tPair j i).1 + (tPair j i).2) + 1 := by
  intro i
  induction i with
  | zero => simp [tPair]
  | succ i ih =>
    rw [show tPair j (i + 1) = ((tPair j i).1 + (tPair j i).2,
        (tPair j i).2 + j * ((tPair j i).1 + (tPair j i).2)) from rfl]
    simp only
    push_cast
    linear_combination ih

theorem hb_part3 (i j : ℕ) (hi : 0 < i) :
    j * T (2 * i - 1) j * (T (2 * i) j) ^ 2 * T (2 * i + 1) j =
      (j * (T (2 * i) j) ^ 2) * (j * (T (2 * i) j) ^ 2 + 1) := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [show 2 * (i' + 1) - 1 = 2 * i' + 1 by omega, hb_Te', hb_To', hb_To',
    show tPair j (i' + 1) = ((tPair j i').1 + (tPair j i').2,
        (tPair j i').2 + j * ((tPair j i').1 + (tPair j i').2)) from rfl]
  simp only
  have c := hb_cas j i'
  zify
  linear_combination (j * (((tPair j i').1 : ℤ) + (tPair j i').2) ^ 2) * c

theorem hb_part4 (i j : ℕ) :
    j * T (2 * i) j * (T (2 * i + 1) j) ^ 2 * T (2 * i + 2) j =
      (j * T (2 * i) j * T (2 * i + 2) j) * (j * T (2 * i) j * T (2 * i + 2) j + 1) := by
  rw [show 2 * i + 2 = 2 * (i + 1) by ring, hb_Te', hb_To', hb_Te',
    show tPair j (i + 1) = ((tPair j i).1 + (tPair j i).2,
        (tPair j i).2 + j * ((tPair j i).1 + (tPair j i).2)) from rfl]
  simp only
  have c := hb_cas j i
  zify
  linear_combination (j * ((tPair j i).1 : ℤ) * ((tPair j i).1 + (tPair j i).2)) * c

open Polynomial

theorem hb_aClosed (j : ℕ) (u : ℝ) (hu : u * u - (j + 2) * u + 1 = 0) : ∀ m : ℕ,
    u ^ m * ((aPair j m).1 : ℝ) = u ^ (2 * m) + 1 ∧
    u ^ m * ((aPair j m).2 : ℝ) = ∑ i ∈ Finset.range (2 * m + 1), u ^ i := by
  intro m
  induction m with
  | zero => simp [aPair]; norm_num
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [show aPair j (m + 1) = ((aPair j m).1 + j * (aPair j m).2,
        (aPair j m).1 + (j + 1) * (aPair j m).2) from rfl]
    simp only
    push_cast
    have hg := geom_sum_mul u (2 * m + 1)
    set G := ∑ i ∈ Finset.range (2 * m + 1), u ^ i with hG
    have h3 : ∑ i ∈ Finset.range (2 * (m + 1) + 1), u ^ i = G + u ^ (2 * m + 1) + u ^ (2 * m + 2) := by
      rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, hG]
    rw [h3]
    constructor
    · rw [show 2 * (m + 1) = 2 * m + 2 by ring]
      linear_combination u * ih1 + (j : ℝ) * u * ih2 - G * hu + (u - 1) * hg
    · linear_combination u * ih1 + ((j : ℝ) + 1) * u * ih2 - G * hu + u * hg

def hbD0 (n : ℕ) : Finset ℕ :=
  if n % 2 = 1 then n.divisors.erase 1 else (2 * n).divisors \ n.divisors

theorem hb_D0prod (n : ℕ) (hn : 1 ≤ n) (u : ℝ) :
    ∏ d ∈ hbD0 n, eval u (cyclotomic d ℝ) =
      if n % 2 = 1 then ∑ i ∈ Finset.range n, u ^ i else u ^ n + 1 := by
  unfold hbD0
  split_ifs with h
  · rw [← eval_prod, prod_cyclotomic_eq_geom_sum (by omega) ℝ, eval_finset_sum]
    simp
  · have hsub : n.divisors ⊆ (2 * n).divisors := Nat.divisors_subset_of_dvd (by omega)
      (dvd_mul_left n 2)
    have h1 := Finset.prod_sdiff (f := fun d => cyclotomic d ℝ) hsub
    rw [prod_cyclotomic_eq_X_pow_sub_one (by omega) ℝ,
      prod_cyclotomic_eq_X_pow_sub_one (by omega) ℝ] at h1
    have hne : (X ^ n - 1 : ℝ[X]) ≠ 0 := by
      have := X_pow_sub_C_ne_zero (R := ℝ) (show 0 < n by omega) 1
      simpa using this
    have h2 : ∏ d ∈ (2 * n).divisors \ n.divisors, cyclotomic d ℝ = X ^ n + 1 := by
      apply mul_right_cancel₀ hne
      rw [h1]; ring
    rw [← eval_prod, h2]; simp

noncomputable def hbD : ℕ → ℕ → Finset ℕ
  | 0, n => hbD0 n
  | r + 1, n => hbD r (Nat.nth Nat.Prime (r + 1) * n) \ hbD r n

theorem hb_c2 (a : ℕ) (ha : Odd a) : Nat.Coprime 2 a :=
  (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by rcases ha with ⟨t, rfl⟩; omega)

theorem hb_par (a n : ℕ) (ha : Odd a) : (a * n) % 2 = n % 2 := by
  rcases ha with ⟨t, rfl⟩
  have h : (2 * t + 1) % 2 = 1 := by omega
  rw [Nat.mul_mod, h, one_mul, Nat.mod_mod]

theorem hb_base : (∀ a n, 1 ≤ n → Odd a → hbD0 n ⊆ hbD0 (a * n)) ∧
    (∀ a b n, 1 ≤ n → Odd a → Odd b → Nat.Coprime a b →
      hbD0 (a * n) ∩ hbD0 (b * n) ⊆ hbD0 n) := by
  constructor
  · intro a n hn ha x hx
    have ha0 : a ≠ 0 := by rcases ha with ⟨t, rfl⟩; omega
    unfold hbD0 at hx ⊢
    rw [hb_par a n ha]
    split_ifs at hx ⊢ with h
    · simp only [Finset.mem_erase, Nat.mem_divisors] at hx ⊢
      exact ⟨hx.1, Dvd.dvd.mul_left hx.2.1 a, by positivity⟩
    · simp only [Finset.mem_sdiff, Nat.mem_divisors, not_and] at hx ⊢
      refine ⟨⟨?_, by positivity⟩, fun hd _ => ?_⟩
      · rw [show 2 * (a * n) = a * (2 * n) by ring]; exact Dvd.dvd.mul_left hx.1.1 a
      · have : x ∣ Nat.gcd (2 * n) (a * n) := Nat.dvd_gcd hx.1.1 hd
        rw [Nat.gcd_mul_right, hb_c2 a ha, one_mul] at this
        exact hx.2 this (by omega)
  · intro a b n hn ha hb hab x hx
    have ha0 : a ≠ 0 := by rcases ha with ⟨t, rfl⟩; omega
    rw [Finset.mem_inter] at hx
    obtain ⟨hx1, hx2⟩ := hx
    unfold hbD0 at hx1 hx2 ⊢
    rw [hb_par a n ha] at hx1
    rw [hb_par b n hb] at hx2
    split_ifs at hx1 hx2 ⊢ with h
    · simp only [Finset.mem_erase, Nat.mem_divisors] at hx1 hx2 ⊢
      have : x ∣ Nat.gcd (a * n) (b * n) := Nat.dvd_gcd hx1.2.1 hx2.2.1
      rw [Nat.gcd_mul_right, hab, one_mul] at this
      exact ⟨hx1.1, this, by omega⟩
    · simp only [Finset.mem_sdiff, Nat.mem_divisors, not_and] at hx1 hx2 ⊢
      refine ⟨⟨?_, by omega⟩, fun hd _ => hx1.2 (Dvd.dvd.mul_left hd a) (by positivity)⟩
      have : x ∣ Nat.gcd (a * (2 * n)) (b * (2 * n)) := by
        apply Nat.dvd_gcd
        · rw [show a * (2 * n) = 2 * (a * n) by ring]; exact hx1.1.1
        · rw [show b * (2 * n) = 2 * (b * n) by ring]; exact hx2.1.1
      rw [Nat.gcd_mul_right, hab, one_mul] at this
      exact this

theorem hb_pr (i : ℕ) (hi : 1 ≤ i) : Nat.Prime (Nat.nth Nat.Prime i) ∧ Odd (Nat.nth Nat.Prime i) := by
  have hp := Nat.prime_nth_prime i
  refine ⟨hp, hp.odd_of_ne_two ?_⟩
  intro h
  rw [← Nat.nth_prime_zero_eq_two] at h
  have := Nat.nth_injective Nat.infinite_setOf_prime h
  omega

theorem hb_cop (i i' : ℕ) (h : i ≠ i') :
    Nat.Coprime (Nat.nth Nat.Prime i) (Nat.nth Nat.Prime i') :=
  (Nat.coprime_primes (Nat.prime_nth_prime i) (Nat.prime_nth_prime i')).mpr
    (fun e => h (Nat.nth_injective Nat.infinite_setOf_prime e))

theorem hb_claim : ∀ r, (∀ a n, 1 ≤ n → Odd a →
      (∀ i, 1 ≤ i → i ≤ r → Nat.Coprime a (Nat.nth Nat.Prime i)) → hbD r n ⊆ hbD r (a * n)) ∧
    (∀ a b n, 1 ≤ n → Odd a → Odd b →
      (∀ i, 1 ≤ i → i ≤ r → Nat.Coprime a (Nat.nth Nat.Prime i)) →
      (∀ i, 1 ≤ i → i ≤ r → Nat.Coprime b (Nat.nth Nat.Prime i)) → Nat.Coprime a b →
      hbD r (a * n) ∩ hbD r (b * n) ⊆ hbD r n) := by
  intro r
  induction r with
  | zero =>
    exact ⟨fun a n hn ha _ => hb_base.1 a n hn ha,
      fun a b n hn ha hb _ _ hab => hb_base.2 a b n hn ha hb hab⟩
  | succ r ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set s := Nat.nth Nat.Prime (r + 1) with hs
    obtain ⟨sp, so⟩ := hb_pr (r + 1) (by omega)
    have hs2 : 2 ≤ s := sp.two_le
    have sc : ∀ i, 1 ≤ i → i ≤ r → Nat.Coprime s (Nat.nth Nat.Prime i) :=
      fun i _ hi => hb_cop (r + 1) i (by omega)
    constructor
    · intro a n hn ha hca x hx
      simp only [hbD, Finset.mem_sdiff] at hx ⊢
      have hca' : ∀ i, 1 ≤ i → i ≤ r → Nat.Coprime a (Nat.nth Nat.Prime i) :=
        fun i h1 h2 => hca i h1 (by omega)
      have has : Nat.Coprime a s := hca (r + 1) (by omega) le_rfl
      refine ⟨?_, fun hm => hx.2 ?_⟩
      · rw [show s * (a * n) = a * (s * n) by ring]
        exact ih1 a (s * n) (by nlinarith) ha hca' hx.1
      · exact ih2 a s n hn ha so hca' sc has (Finset.mem_inter.mpr ⟨hm, hx.1⟩)
    · intro a b n hn ha hb hca hcb hab x hx
      simp only [hbD, Finset.mem_sdiff, Finset.mem_inter] at hx ⊢
      have hca' : ∀ i, 1 ≤ i → i ≤ r → Nat.Coprime a (Nat.nth Nat.Prime i) :=
        fun i h1 h2 => hca i h1 (by omega)
      have hcb' : ∀ i, 1 ≤ i → i ≤ r → Nat.Coprime b (Nat.nth Nat.Prime i) :=
        fun i h1 h2 => hcb i h1 (by omega)
      refine ⟨?_, fun hm => hx.1.2 (ih1 a n hn ha hca' hm)⟩
      have e1 : s * (a * n) = a * (s * n) := by ring
      have e2 : s * (b * n) = b * (s * n) := by ring
      rw [e1] at hx; rw [e2] at hx
      exact ih2 a b (s * n) (by nlinarith) ha hb hca' hcb' hab
        (Finset.mem_inter.mpr ⟨hx.1.1, hx.2.1⟩)

theorem hb_two : ∀ r n d, d ∈ hbD r n → 2 ≤ d := by
  intro r
  induction r with
  | zero =>
    intro n d hd
    simp only [hbD, hbD0] at hd
    split_ifs at hd
    · simp only [Finset.mem_erase, Nat.mem_divisors] at hd
      have := Nat.pos_of_dvd_of_pos hd.2.1 (by omega)
      omega
    · simp only [Finset.mem_sdiff, Nat.mem_divisors, not_and] at hd
      have h0 : n ≠ 0 := by intro h; rw [h] at hd; simp at hd
      have := Nat.pos_of_dvd_of_pos hd.1.1 (by omega)
      have h1 : d ≠ 1 := by intro e; rw [e] at hd; exact hd.2 (one_dvd n) h0
      omega
  | succ r ih =>
    intro n d hd
    simp only [hbD, Finset.mem_sdiff] at hd
    exact ih _ d hd.1

noncomputable def hbE : ℕ → ℕ → ℤ
  | 0, n => ((n / 2 : ℕ) : ℤ)
  | r + 1, n => hbE r (Nat.nth Nat.Prime (r + 1) * n) - hbE r n

theorem hb_cpos (u : ℝ) (hu1 : 1 ≤ u) (d : ℕ) (hd : 2 ≤ d) : 0 < eval u (cyclotomic d ℝ) := by
  rcases eq_or_lt_of_le hd with h | h
  · rw [← h, cyclotomic_two]; simp; linarith
  · exact cyclotomic_pos h u

theorem hb_ppos (u : ℝ) (hu1 : 1 ≤ u) (r n : ℕ) :
    0 < ∏ d ∈ hbD r n, eval u (cyclotomic d ℝ) :=
  Finset.prod_pos (fun d hd => hb_cpos u hu1 d (hb_two r n d hd))

theorem hb_form (j : ℕ) (u : ℝ) (hu : u * u - (j + 2) * u + 1 = 0) (hu1 : 1 ≤ u) :
    ∀ r n, 1 ≤ n → ((stage r n j : ℚ) : ℝ) * u ^ (hbE r n) =
      ∏ d ∈ hbD r n, eval u (cyclotomic d ℝ) := by
  have hu0 : u ≠ 0 := by linarith
  intro r
  induction r with
  | zero =>
    intro n hn
    rw [show stage 0 n j = (A n j : ℚ) from rfl, Rat.cast_natCast, hbE, zpow_natCast,
      show hbD 0 n = hbD0 n from rfl, hb_D0prod n hn u]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [A, if_pos (by omega), if_neg (by omega), show 2 * m / 2 = m by omega, mul_comm]
      exact (hb_aClosed j u hu m).1
    · rw [A, if_neg (by omega), if_pos (by omega), show (2 * m + 1) / 2 = m by omega, mul_comm]
      exact (hb_aClosed j u hu m).2
  | succ r ih =>
    intro n hn
    set s := Nat.nth Nat.Prime (r + 1) with hs
    obtain ⟨sp, so⟩ := hb_pr (r + 1) (by omega)
    have hsn : 1 ≤ s * n := by have := sp.two_le; nlinarith
    have hsub : hbD r n ⊆ hbD r (s * n) :=
      (hb_claim r).1 s n hn so (fun i _ hi => hb_cop (r + 1) i (by omega))
    have hY := ih (s * n) hsn
    have hX := ih n hn
    have hXp := hb_ppos u hu1 r n
    have hsd := Finset.prod_sdiff (f := fun d => eval u (cyclotomic d ℝ)) hsub
    rw [show stage (r + 1) n j = stage r (s * n) j / stage r n j from rfl, Rat.cast_div,
      show hbE (r + 1) n = hbE r (s * n) - hbE r n from rfl,
      show hbD (r + 1) n = hbD r (s * n) \ hbD r n from rfl, zpow_sub₀ hu0]
    have hX0 : ((stage r n j : ℚ) : ℝ) ≠ 0 := by
      intro h; rw [h, zero_mul] at hX; linarith
    have hE0 : u ^ hbE r n ≠ 0 := zpow_ne_zero _ hu0
    have hP0 : ∏ d ∈ hbD r n, eval u (cyclotomic d ℝ) ≠ 0 := ne_of_gt hXp
    rw [← hsd, ← hX] at hY
    field_simp
    have := hY
    apply mul_right_cancel₀ hE0
    rw [hY]; ring

theorem hb_zero (j : ℕ) : ∀ r, stage r 0 j = 2 ∨ stage r 0 j = 1 := by
  intro r
  induction r with
  | zero => left; rfl
  | succ r ih =>
    right
    rw [show stage (r + 1) 0 j = stage r (Nat.nth Nat.Prime (r + 1) * 0) j / stage r 0 j from rfl,
      mul_zero]
    rcases ih with h | h <;> rw [h] <;> norm_num

theorem hb_part2 (r n j : ℕ) : ∃ z : ℤ, stage r n j = z := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases hb_zero j r with h | h
    · exact ⟨2, by rw [h]; norm_num⟩
    · exact ⟨1, by rw [h]; norm_num⟩
  set w : ℝ := Real.sqrt (((j : ℝ) + 2) ^ 2 - 4) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w ^ 2 = ((j : ℝ) + 2) ^ 2 - 4 :=
    Real.sq_sqrt (by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  set u : ℝ := ((j : ℝ) + 2 + w) / 2 with hu_def
  have hu : u * u - (j + 2) * u + 1 = 0 := by rw [hu_def]; linear_combination hw2 / 4
  have hu1 : 1 ≤ u := by rw [hu_def]; have : (0 : ℝ) ≤ j := by positivity
                         linarith
  have hu0 : u ≠ 0 := by linarith
  have hint : IsIntegral ℤ u := by
    refine ⟨X ^ 2 - C ((j : ℤ) + 2) * X + 1, ?_, ?_⟩
    · have : (X ^ 2 - C ((j : ℤ) + 2) * X + 1 : ℤ[X]) = X ^ 2 + (-C ((j : ℤ) + 2) * X + 1) := by
        ring
      rw [this]
      exact monic_X_pow_add (by compute_degree!)
    · simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X, eval₂_one]
      simp
      linear_combination hu
  have hinv : IsIntegral ℤ u⁻¹ := by
    have h1 : u * ((j : ℝ) + 2 - u) = 1 := by linear_combination -hu
    have e : u⁻¹ = algebraMap ℤ ℝ ((j : ℤ) + 2) - u := by
      rw [inv_eq_of_mul_eq_one_right h1]; simp
    rw [e]
    exact (isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := (j : ℤ) + 2)).sub hint
  have hcyc : ∀ d, IsIntegral ℤ (eval u (cyclotomic d ℝ)) := by
    intro d
    rw [← map_cyclotomic_int, eval_map, ← algebraMap_int_eq, ← aeval_def]
    exact .of_mem_of_fg _ hint.fg_adjoin_singleton _ (aeval_mem_adjoin_singleton _ _)
  have hprod : IsIntegral ℤ (∏ d ∈ hbD r n, eval u (cyclotomic d ℝ)) := by
    refine Finset.prod_induction _ (fun x => IsIntegral ℤ x) (fun a b ha hb => ha.mul hb)
      isIntegral_one (fun d _ => hcyc d)
  have hpow : ∀ e : ℤ, IsIntegral ℤ (u ^ e) := by
    intro e
    rcases Int.eq_nat_or_neg e with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast]; exact hint.pow k
    · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hinv.pow k
  have hf := hb_form j u hu hu1 r n hn
  have hq : ((stage r n j : ℚ) : ℝ) = (∏ d ∈ hbD r n, eval u (cyclotomic d ℝ)) * u ^ (-hbE r n) := by
    rw [← hf, mul_assoc, ← zpow_add₀ hu0]; simp
  have hI : IsIntegral ℤ (algebraMap ℚ ℝ (stage r n j)) := by
    rw [show algebraMap ℚ ℝ (stage r n j) = ((stage r n j : ℚ) : ℝ) from rfl, hq]
    exact hprod.mul (hpow _)
  rw [isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective] at hI
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hI
  exact ⟨y, by rw [← hy]; simp⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a192062.main :=
  ⟨hb_part1, hb_part2, hb_part3, hb_part4⟩
