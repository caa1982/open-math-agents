import FormalConjectures.GreensOpenProblems.«31»

namespace OMA.G31C

open Finset

private def ind (c d j : ℤ) : ℤ := if c < j ∧ j ≤ d then 1 else 0
private def phi (t j : ℤ) : ℤ := 41 - 27 * ind (-2 * t) (-t) j + 9 * ind (-t) 0 j - 3 * ind 0 t j + ind t (2 * t) j
private def U (t a j : ℤ) : ℤ := ind (a - 2 * t) a j + 2 * ind (a - t) a j
private def cc (t d : ℤ) : ℤ := if d ≤ t then 10 * t - 7 * d else if d ≤ 2 * t then 3 * (2 * t - d) else 0

private lemma ind_mul (c d c' d' j : ℤ) : ind c d j * ind c' d' j = ind (max c c') (min d d') j := by
  unfold ind; split_ifs <;> omega

private lemma sum_ind (lo hi c d : ℤ) : ∑ j ∈ Ioc lo hi, ind c d j = ((min hi d - max lo c).toNat : ℤ) := by
  have hf : (Ioc lo hi).filter (fun j => c < j ∧ j ≤ d) = Ioc (max lo c) (min hi d) := by
    ext j; simp only [mem_filter, mem_Ioc, max_lt_iff, le_min_iff]; tauto
  unfold ind; rw [sum_ite, sum_const_zero, add_zero, sum_const, hf, Int.card_Ioc]; simp

private lemma cover (t N a : ℤ) (ht : 0 < t) (ha1 : 1 ≤ a) (haN : a ≤ N) :
    164 * t ≤ ∑ j ∈ Ioc (-2 * t) N, phi t j * U t a j := by
  have e j : phi t j * U t a j =
      41 * ind (a - 2 * t) a j + 82 * ind (a - t) a j - 27 * ind (max (-2 * t) (a - 2 * t)) (min (-t) a) j
      - 54 * ind (max (-2 * t) (a - t)) (min (-t) a) j + 9 * ind (max (-t) (a - 2 * t)) (min 0 a) j
      + 18 * ind (max (-t) (a - t)) (min 0 a) j - 3 * ind (max 0 (a - 2 * t)) (min t a) j
      - 6 * ind (max 0 (a - t)) (min t a) j + ind (max t (a - 2 * t)) (min (2 * t) a) j
      + 2 * ind (max t (a - t)) (min (2 * t) a) j := by simp only [← ind_mul]; unfold phi U; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ind]
  rcases le_or_gt a t with h1 | h1 <;> rcases le_or_gt a (2 * t) with h2 | h2 <;>
    rcases le_or_gt a (3 * t) with h3 | h3 <;> rcases le_or_gt a (4 * t) with h4 | h4 <;>
    (try simp (disch := omega) only [max_eq_left, max_eq_right, min_eq_left, min_eq_right,
      Int.toNat_of_nonneg, Int.toNat_of_nonpos, Nat.cast_zero]) <;> omega

private lemma corr_le (t N a b : ℤ) (ht : 0 < t) (ha1 : 1 ≤ a) (hab : a ≤ b) (hbN : b ≤ N) :
    ∑ j ∈ Ioc (-2 * t) N, U t a j * U t b j ≤ cc t (b - a) := by
  have e j : U t a j * U t b j = ind (max (a - 2 * t) (b - 2 * t)) (min a b) j
      + 2 * ind (max (a - 2 * t) (b - t)) (min a b) j + 2 * ind (max (a - t) (b - 2 * t)) (min a b) j
      + 4 * ind (max (a - t) (b - t)) (min a b) j := by simp only [← ind_mul]; unfold U; ring
  simp only [e, sum_add_distrib, ← mul_sum, sum_ind]; unfold cc; split_ifs <;> omega

private lemma core (A : Finset ℕ) (N t : ℕ) (ht : 0 < t) (h2t : 2 * t ≤ N) (hA : A ⊆ Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    (164 * (t : ℤ) * A.card) ^ 2 ≤ (1681 * (N : ℤ) + 2542 * t) * (16 * (t : ℤ) ^ 2 + 10 * t * A.card) := by
  have htz : (0 : ℤ) < t := by exact_mod_cast ht
  have hNz : 2 * (t : ℤ) ≤ N := by exact_mod_cast h2t
  have hmem a (ha : a ∈ A) : (1 : ℤ) ≤ a ∧ (a : ℤ) ≤ N := by
    have := mem_Icc.1 (hA ha); exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have hcov : 164 * (t : ℤ) * A.card ≤ ∑ j ∈ Ioc (-2 * (t : ℤ)) N, phi t j * ∑ a ∈ A, U t a j := by
    simp only [mul_sum]; rw [sum_comm]
    have := card_nsmul_le_sum A _ _ fun a ha => cover t N a htz (hmem a ha).1 (hmem a ha).2
    rw [nsmul_eq_mul] at this; linarith
  have hphi : ∑ j ∈ Ioc (-2 * (t : ℤ)) N, phi t j ^ 2 = 1681 * (N : ℤ) + 2542 * t := by
    have ps j : phi t j ^ 2 = 1681 - 1485 * ind (-2 * t) (-t) j + 819 * ind (-t) 0 j - 237 * ind 0 t j + 83 * ind t (2 * t) j := by
      unfold phi ind; split_ifs <;> first | omega | norm_num
    simp only [ps, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ind, sum_const, Int.card_Ioc, nsmul_eq_mul]; omega
  let F (a b : ℕ) := ∑ j ∈ Ioc (-2 * (t : ℤ)) N, U t a j * U t b j
  let g (e : ℕ) := cc t ((e : ℤ) + 1)
  have hcc : ∑ e ∈ range (2 * t), g e = 8 * (t : ℤ) ^ 2 - 5 * t := by
    have ls (x β : ℤ) (n : ℕ) : 2 * ∑ k ∈ range n, (x + β * k) = 2 * n * x + β * n * (n - 1) := by
      induction n with | zero => simp | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
    rw [two_mul, sum_range_add,
      sum_congr rfl fun e he => show g e = (10 * (t : ℤ) - 7) + (-7) * e by
        have := mem_range.1 he; unfold g cc; rw [if_pos (by omega)]; ring,
      sum_congr rfl fun e he => show g (t + e) = (3 * (t : ℤ) - 3) + (-3) * e by
        have := mem_range.1 he; unfold g cc; rw [if_neg (by push_cast; omega), if_pos (by push_cast; omega)]; push_cast; ring]
    nlinarith [ls (10 * (t : ℤ) - 7) (-7) t, ls (3 * (t : ℤ) - 3) (-3) t]
  have hp : ∑ a ∈ A, ∑ b ∈ A, F a b ≤ A.card * (10 * (t : ℤ)) + 2 * ∑ e ∈ range (2 * t), g e := by
    rw [← sum_product' (f := F), ← diag_union_offDiag A, sum_union (disjoint_diag_offDiag A)]
    have h1 : ∑ p ∈ A.diag, F p.1 p.2 ≤ A.card * (10 * (t : ℤ)) := by
      rw [sum_diag]
      exact (sum_le_sum fun a ha => by simpa [F, cc] using corr_le t N a a htz (hmem a ha).1 le_rfl (hmem a ha).2).trans_eq
        (by rw [sum_const, nsmul_eq_mul])
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1 - 1) ((A.offDiag.filter fun p => p.1 < p.2 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := fun p hp q hq hpq => by
      simp only [mem_coe, mem_filter, mem_offDiag] at hp hq
      have := IsSidon.eq_of_tsub hS hp.1.2.1 hp.1.1 hq.1.2.1 hq.1.1 hp.2 hq.2 (by dsimp at hpq; omega)
      exact Prod.ext this.2 this.1
    have hL : ∑ p ∈ A.offDiag.filter (fun p => p.1 < p.2), F p.1 p.2 ≤ ∑ e ∈ range (2 * t), g e := calc
      _ ≤ ∑ p ∈ A.offDiag.filter (fun p => p.1 < p.2), g (p.2 - p.1 - 1) := sum_le_sum fun p hp => by
            simp only [mem_filter, mem_offDiag] at hp; dsimp [F, g]
            rw [show ((p.2 - p.1 - 1 : ℕ) : ℤ) + 1 = (p.2 : ℤ) - p.1 by omega]
            exact corr_le t N p.1 p.2 htz (hmem p.1 hp.1.1).1 (by exact_mod_cast hp.2.le) (hmem p.2 hp.1.2.1).2
      _ = ∑ e ∈ (A.offDiag.filter fun p => p.1 < p.2).image (fun p : ℕ × ℕ => p.2 - p.1 - 1), g e := (sum_image hinj).symm
      _ ≤ ∑ e ∈ (A.offDiag.filter fun p => p.1 < p.2).image (fun p : ℕ × ℕ => p.2 - p.1 - 1) ∪ range (2 * t), g e :=
            sum_le_sum_of_subset_of_nonneg subset_union_left fun e _ _ => by unfold g cc; split_ifs <;> omega
      _ = ∑ e ∈ range (2 * t), g e := (sum_subset subset_union_right fun e _ he => by
            have : 2 * t ≤ e := by simpa using he
            unfold g cc; split_ifs <;> omega).symm
    have hR : ∑ p ∈ A.offDiag.filter (fun p => ¬ p.1 < p.2), F p.1 p.2 = ∑ p ∈ A.offDiag.filter (fun p => p.1 < p.2), F p.1 p.2 := by
      refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun p _ => p.swap_swap) (fun p _ => p.swap_swap)
        fun p _ => sum_congr rfl fun _ _ => mul_comm _ _
      all_goals intro p hp; simp only [mem_filter, mem_offDiag, Prod.fst_swap, Prod.snd_swap] at hp ⊢; exact ⟨⟨hp.1.2.1, hp.1.1, fun h => hp.1.2.2 h.symm⟩, by omega⟩
    rw [← sum_filter_add_sum_filter_not A.offDiag (fun p => p.1 < p.2), hR]; linarith
  have hB : ∑ j ∈ Ioc (-2 * (t : ℤ)) N, (∑ a ∈ A, U t a j) ^ 2 ≤ 16 * (t : ℤ) ^ 2 + 10 * t * A.card := by
    have e : ∑ j ∈ Ioc (-2 * (t : ℤ)) N, (∑ a ∈ A, U t a j) ^ 2 = ∑ a ∈ A, ∑ b ∈ A, F a b := by
      simp only [sq, sum_mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
    rw [e]; rw [hcc] at hp; nlinarith
  calc (164 * (t : ℤ) * A.card) ^ 2 ≤ (∑ j ∈ Ioc (-2 * (t : ℤ)) N, phi t j * ∑ a ∈ A, U t a j) ^ 2 := pow_le_pow_left₀ (by positivity) hcov 2
    _ ≤ (∑ j ∈ Ioc (-2 * (t : ℤ)) N, phi t j ^ 2) * ∑ j ∈ Ioc (-2 * (t : ℤ)) N, (∑ a ∈ A, U t a j) ^ 2 := sum_mul_sq_le_sq_mul_sq ..
    _ = (1681 * (N : ℤ) + 2542 * t) * ∑ j ∈ Ioc (-2 * (t : ℤ)) N, (∑ a ∈ A, U t a j) ^ 2 := by rw [hphi]
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)

private lemma endgame (y τ K : ℝ) (hy : 100 ≤ y) (h1 : 16 / 25 * y ^ 3 ≤ τ) (h2 : τ < 16 / 25 * y ^ 3 + 1)
    (hK : y ^ 2 + 49 / 50 * y < K) : (1681 * y ^ 4 + 2542 * τ) * (16 * τ + 10 * K) < 26896 * τ * K ^ 2 := by
  have hyy : 100 * y ≤ y ^ 2 := by nlinarith
  have hy3 : 10000 * y ≤ y ^ 3 := by nlinarith
  have hτ0 : 0 < τ := by linarith [show (0 : ℝ) < 16 / 25 * y ^ 3 by positivity]
  have hD1 : 0 ≤ 16 / 25 * y ^ 3 * (26896 * (y ^ 2 + 49 / 50 * y) - 25420) - 16810 * y ^ 4 := by
    rw [show 16 / 25 * y ^ 3 * (26896 * (y ^ 2 + 49 / 50 * y) - 25420) - 16810 * y ^ 4 =
      y ^ 3 * (430336 / 25 * y ^ 2 + 36982 / 625 * y - 81344 / 5) by ring]
    exact mul_nonneg (by positivity) (by nlinarith)
  have hD : 0 ≤ 26896 * τ * (y ^ 2 + 49 / 50 * y) - 10 * (1681 * y ^ 4 + 2542 * τ) := by
    have := mul_le_mul_of_nonneg_right h1 (by nlinarith : (0 : ℝ) ≤ 26896 * (y ^ 2 + 49 / 50 * y) - 25420)
    linarith [show 26896 * τ * (y ^ 2 + 49 / 50 * y) - 10 * (1681 * y ^ 4 + 2542 * τ) = τ * (26896 * (y ^ 2 + 49 / 50 * y) - 25420) - 16810 * y ^ 4 by ring]
  have hB : (y ^ 2 + 49 / 50 * y) * (26896 * τ * (y ^ 2 + 49 / 50 * y) - 10 * (1681 * y ^ 4 + 2542 * τ)) ≤
      K * (26896 * τ * K - 10 * (1681 * y ^ 4 + 2542 * τ)) :=
    mul_le_mul hK.le (by linarith [mul_le_mul_of_nonneg_left hK.le (by positivity : (0 : ℝ) ≤ 26896 * τ)]) hD (by linarith [show (0 : ℝ) ≤ y ^ 2 + 49 / 50 * y by positivity])
  let P (u : ℝ) := 26896 * u * (y ^ 2 + 49 / 50 * y) ^ 2 - (1681 * y ^ 4 + 2542 * u) * (16 * u + 10 * (y ^ 2 + 49 / 50 * y))
  have g1 : 0 < P (16 / 25 * y ^ 3) := by
    rw [show P (16 / 25 * y ^ 3) = y ^ 4 * (168182 / 625 * y ^ 2 - 253293941 / 15625 * y - 1992928 / 125) by dsimp [P]; ring]
    exact mul_pos (by positivity) (by nlinarith)
  have g2 : 0 < P (16 / 25 * y ^ 3 + 1) := by
    rw [show P (16 / 25 * y ^ 3 + 1) = P (16 / 25 * y ^ 3) + (656 * y ^ 3 + 256824 / 625 * y ^ 2 - 124558 / 5 * y - 40672) by dsimp [P]; ring]
    linarith [show (0 : ℝ) < 656 * y ^ 3 + 256824 / 625 * y ^ 2 - 124558 / 5 * y - 40672 by nlinarith]
  have gpos : 0 < P τ := by
    rw [show P τ = (16 / 25 * y ^ 3 + 1 - τ) * P (16 / 25 * y ^ 3) + (τ - 16 / 25 * y ^ 3) * P (16 / 25 * y ^ 3 + 1) +
      40672 * (τ - 16 / 25 * y ^ 3) * (16 / 25 * y ^ 3 + 1 - τ) by dsimp [P]; ring]
    linarith [mul_pos (sub_pos.2 h2) g1, mul_nonneg (sub_nonneg.2 h1) g2.le,
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 40672) (sub_nonneg.2 h1)) (sub_pos.2 h2).le]
  dsimp [P] at gpos; nlinarith [hB, gpos]

private lemma bound (N : ℕ) (hN : 100000000 ≤ N) (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    (A.card : ℝ) ≤ Real.sqrt N + 49 / 50 * Real.sqrt (Real.sqrt N) := by
  let y := Real.sqrt (Real.sqrt N)
  have hsN : (10000 : ℝ) ≤ Real.sqrt N := (Real.le_sqrt' (by norm_num)).2 (by norm_num; exact_mod_cast hN)
  have hy100 : 100 ≤ y := (Real.le_sqrt' (by norm_num)).2 (by linarith)
  have hy2 : y ^ 2 = Real.sqrt N := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hy4 : y ^ 4 = N := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2]; exact Real.sq_sqrt (Nat.cast_nonneg N)
  have h1 : 16 / 25 * y ^ 3 ≤ (⌈16 / 25 * y ^ 3⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈16 / 25 * y ^ 3⌉₊ : ℝ) < 16 / 25 * y ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have ht : 0 < ⌈16 / 25 * y ^ 3⌉₊ := Nat.ceil_pos.2 (by positivity)
  have h2t : 2 * ⌈16 / 25 * y ^ 3⌉₊ ≤ N := by
    have h3 : (1000000 : ℝ) ≤ y ^ 3 := by nlinarith [mul_le_mul hy100 hy100 (by norm_num) (by linarith)]
    exact_mod_cast (show (2 : ℝ) * (⌈16 / 25 * y ^ 3⌉₊ : ℝ) ≤ N by rw [← hy4, show y ^ 4 = y * y ^ 3 by ring]; nlinarith [mul_le_mul_of_nonneg_right hy100 (by positivity : (0 : ℝ) ≤ y ^ 3)])
  have hcR : (164 * (⌈16 / 25 * y ^ 3⌉₊ : ℝ) * A.card) ^ 2 ≤
      (1681 * y ^ 4 + 2542 * (⌈16 / 25 * y ^ 3⌉₊ : ℝ)) * (16 * (⌈16 / 25 * y ^ 3⌉₊ : ℝ) ^ 2 + 10 * (⌈16 / 25 * y ^ 3⌉₊ : ℝ) * A.card) := by
    rw [hy4]; exact_mod_cast core A N ⌈16 / 25 * y ^ 3⌉₊ ht h2t hA hS
  rw [show Real.sqrt N + 49 / 50 * Real.sqrt (Real.sqrt N) = y ^ 2 + 49 / 50 * y by rw [hy2]]; by_contra! hcon
  have hend := endgame y (⌈16 / 25 * y ^ 3⌉₊ : ℝ) (A.card : ℝ) hy100 h1 h2 hcon
  have hτ0 : (0 : ℝ) < (⌈16 / 25 * y ^ 3⌉₊ : ℝ) := by exact_mod_cast ht
  rw [show (164 * (⌈16 / 25 * y ^ 3⌉₊ : ℝ) * A.card) ^ 2 = (⌈16 / 25 * y ^ 3⌉₊ : ℝ) * (26896 * (⌈16 / 25 * y ^ 3⌉₊ : ℝ) * (A.card : ℝ) ^ 2) by ring,
    show (1681 * y ^ 4 + 2542 * (⌈16 / 25 * y ^ 3⌉₊ : ℝ)) * (16 * (⌈16 / 25 * y ^ 3⌉₊ : ℝ) ^ 2 + 10 * (⌈16 / 25 * y ^ 3⌉₊ : ℝ) * A.card) =
      (⌈16 / 25 * y ^ 3⌉₊ : ℝ) * ((1681 * y ^ 4 + 2542 * (⌈16 / 25 * y ^ 3⌉₊ : ℝ)) * (16 * (⌈16 / 25 * y ^ 3⌉₊ : ℝ) + 10 * A.card)) by ring] at hcR
  linarith [le_of_mul_le_mul_left hcR hτ0]

end OMA.G31C

open Finset OMA.G31C in
theorem OMA.solution : type_of% @Green31.green_31.variants.upper_cho25 := by
  refine ⟨0, Filter.eventually_atTop.2 ⟨100000000, fun N hN => ?_⟩⟩
  have hle : (Green31.F N : ℝ) ≤ Real.sqrt N + 49 / 50 * Real.sqrt (Real.sqrt N) :=
    (Nat.cast_le.2 (Finset.sup_le fun B hB => by rw [mem_filter, mem_powerset] at hB; exact Nat.le_floor (bound N hN B hB.1 hB.2))).trans
      (Nat.floor_le (by positivity))
  rw [show (N : ℝ) ^ (4⁻¹ : ℝ) = Real.sqrt (Real.sqrt N) by rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg N)]; norm_num]
  linarith [Real.sqrt_nonneg (Real.sqrt (N : ℝ))]
