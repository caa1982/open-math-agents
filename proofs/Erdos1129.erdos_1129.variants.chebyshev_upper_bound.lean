import FormalConjectures.ErdosProblems.«1129»

namespace OMA.E1129
open Erdos1129 Finset Real Polynomial

private noncomputable def fdist (d : ℝ) : ℝ := min 1 (1 / (π * d))
private noncomputable def gharm (i : ℕ) : ℝ := if i = 0 then 1 else 1 / (π * i)

private lemma half_sum (s : ℝ) (N : ℕ) (J : Finset ℤ) (hJ : ∀ j ∈ J, (j : ℝ) ≤ s ∧ s - j ≤ N) :
    ∑ j ∈ J, fdist (s - j) ≤ ∑ i ∈ range (N + 1), gharm i := by
  let φ (j : ℤ) : ℕ := (⌊s⌋ - j).toNat
  have hle (j) (hj : j ∈ J) : j ≤ ⌊s⌋ := Int.le_floor.2 (hJ j hj).1
  have hinj : Set.InjOn φ J := fun a ha b hb hab => by have := hle a ha; have := hle b hb; dsimp [φ] at hab; omega
  calc ∑ j ∈ J, fdist (s - j) ≤ ∑ j ∈ J, gharm (φ j) := sum_le_sum fun j hj => by
        have h1 := hle j hj
        have h3 : (φ j : ℝ) ≤ s - j := by
          have : ((φ j : ℕ) : ℝ) = ((⌊s⌋ - j : ℤ) : ℝ) := by exact_mod_cast (by dsimp [φ]; omega : ((φ j : ℕ) : ℤ) = ⌊s⌋ - j)
          rw [this]; push_cast; linarith [Int.floor_le s]
        unfold fdist gharm; split_ifs with hi
        · exact min_le_left _ _
        · have : (0 : ℝ) < φ j := by exact_mod_cast Nat.pos_of_ne_zero hi
          exact (min_le_right _ _).trans (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h3 pi_pos.le))
    _ = ∑ i ∈ J.image φ, gharm i := (sum_image hinj).symm
    _ ≤ ∑ i ∈ range (N + 1), gharm i := sum_le_sum_of_subset_of_nonneg (fun i hi => by
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hi; rw [mem_range]
        have h1 := hle j hj
        have h5 : ⌊s⌋ - j ≤ (N : ℤ) := by exact_mod_cast (by push_cast; linarith [Int.floor_le s, (hJ j hj).2] : ((⌊s⌋ - j : ℤ) : ℝ) ≤ N)
        dsimp [φ]; omega) fun i _ _ => by
        unfold gharm; split_ifs
        · norm_num
        · have := pi_pos; positivity

private lemma window_sum (s : ℝ) (N : ℕ) (J : Finset ℤ) (hJ : ∀ j ∈ J, |s - j| ≤ N) :
    ∑ j ∈ J, fdist |s - j| ≤ 2 + (2 / π) * (1 + log N) := by
  rw [← sum_filter_add_sum_filter_not J fun j : ℤ => (j : ℝ) ≤ s]
  have hl : ∑ j ∈ J.filter (fun j : ℤ => (j : ℝ) ≤ s), fdist |s - j| ≤ ∑ i ∈ range (N + 1), gharm i := by
    rw [sum_congr rfl fun j hj => by rw [abs_of_nonneg (by linarith [(mem_filter.1 hj).2])]]
    exact half_sum s N _ fun j hj => let h := mem_filter.1 hj; ⟨h.2, by linarith [(abs_le.1 (hJ j h.1)).2]⟩
  have hr : ∑ j ∈ J.filter (fun j : ℤ => ¬ (j : ℝ) ≤ s), fdist |s - j| ≤ ∑ i ∈ range (N + 1), gharm i := by
    let J' := (J.filter fun j : ℤ => ¬ (j : ℝ) ≤ s).image (-·)
    have h1 : ∑ j ∈ J.filter (fun j : ℤ => ¬ (j : ℝ) ≤ s), fdist |s - j| = ∑ j ∈ J', fdist (-s - j) := by
      rw [sum_image fun _ _ _ _ h => neg_injective h]
      refine sum_congr rfl fun j hj => ?_
      rw [abs_of_neg (by linarith [lt_of_not_ge (mem_filter.1 hj).2]), neg_sub]; push_cast; ring_nf
    rw [h1]
    exact half_sum (-s) N J' fun j hj => by
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hj; have h := mem_filter.1 hk
      have := abs_le.1 (hJ k h.1); push_cast; exact ⟨by linarith, by linarith⟩
  have hsg : ∑ i ∈ range (N + 1), gharm i = 1 + (1 / π) * ∑ i ∈ range N, (1 : ℝ) / (i + 1) := by
    rw [sum_range_succ', mul_sum, add_comm, show gharm 0 = 1 by simp [gharm]]
    congr 1; refine sum_congr rfl fun i _ => ?_; simp only [gharm, Nat.succ_ne_zero, ↓reduceIte]; push_cast; field_simp
  have hharm : ∑ i ∈ range N, (1 : ℝ) / (i + 1) ≤ 1 + log N := by
    have := harmonic_le_one_add_log N; have e : (harmonic N : ℝ) = ∑ i ∈ range N, (1 : ℝ) / (i + 1) := by simp [harmonic]
    linarith
  have := mul_le_mul_of_nonneg_left hharm (show 0 ≤ 1 / π by positivity)
  have e3 : (2 / π) * (1 + log N) = 2 * ((1 / π) * (1 + log N)) := by ring
  linarith

private lemma term_bd {c M : ℝ} {n : ℕ} (hn : 1 ≤ n) (h0 : M ≠ 0) (h1 : |M| ≤ π / 2)
    (hc1 : |c| ≤ 1) (hc2 : |c| ≤ 2 * n * |M|) : |c| * (|cos M| / |sin M|) / (2 * n) ≤ fdist (2 * n * |M| / π) := by
  have hu : 0 < |M| := abs_pos.2 h0; have hpi := pi_pos; have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : |cos M| / |sin M| ≤ 1 / |M| := by
    have habs : |sin M| = sin |M| := by
      rcases le_or_gt 0 M with h | h
      · rw [abs_of_nonneg h]; exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h (by rw [abs_of_nonneg h] at h1; linarith))
      · rw [abs_of_neg h, ← abs_neg, ← sin_neg]; exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by rw [abs_of_neg h] at h1; linarith))
    rw [habs, ← cos_abs M]
    have hsin : 0 < sin |M| := sin_pos_of_pos_of_lt_pi hu (by linarith)
    rw [abs_of_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h1), div_le_div_iff₀ hsin hu]
    rcases lt_or_eq_of_le h1 with h2 | h2
    · have ht := le_tan hu.le h2; rw [tan_eq_sin_div_cos, le_div_iff₀ (cos_pos_of_mem_Ioo ⟨by linarith, h2⟩)] at ht; linarith
    · rw [h2, cos_pi_div_two, sin_pi_div_two]; linarith
  have hq0 : 0 ≤ |cos M| / |sin M| := by positivity
  refine le_min ((div_le_one (by positivity)).2 <| (mul_le_mul hc2 hq hq0 (by positivity)).trans_eq (by field_simp)) ?_
  rw [show 1 / (π * (2 * n * |M| / π)) = 1 * (1 / |M|) / (2 * n) by field_simp]
  exact div_le_div_of_nonneg_right (mul_le_mul hc1 hq hq0 (by norm_num)) (by positivity)

private noncomputable def j2 (n m : ℕ) (s : ℝ) : ℤ := if s + m + 1 ≤ n then -((m : ℤ) + 1) else 2 * (n : ℤ) - 1 - m

private lemma per_term {n m : ℕ} (hn : 1 ≤ n) (hm : m < n) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθπ : θ ≤ π)
    (hne : cos θ ≠ cos ((2 * m + 1) * π / (2 * n))) :
    |cos (n * θ)| * |sin ((2 * m + 1) * π / (2 * n))| / (n * |cos θ - cos ((2 * m + 1) * π / (2 * n))|) ≤
      fdist |(n * θ / π - 1 / 2) - (m : ℤ)| + fdist |(n * θ / π - 1 / 2) - j2 n m (n * θ / π - 1 / 2)| := by
  set θk := (2 * m + 1) * π / (2 * n); set s := n * θ / π - 1 / 2
  have hpi := pi_pos
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  have hθk0 : 0 < θk := by positivity
  have hθkπ : θk < π := (div_lt_iff₀ (by positivity)).2 (by nlinarith)
  have hnθk : (n : ℝ) * θk = (2 * m + 1) * π / 2 := by dsimp [θk]; field_simp
  have hcosk : cos (n * θk) = 0 := cos_eq_zero_iff.2 ⟨m, by rw [hnθk]; push_cast; ring⟩
  have hsink : |sin (n * θk)| ≤ 1 := abs_sin_le_one _
  set M := (θ - θk) / 2; set P := (θ + θk) / 2; set c := cos (n * θ)
  have hsub : cos θ - cos θk = -2 * sin P * sin M := cos_sub_cos θ θk
  have hsP : sin P ≠ 0 := fun h => hne (by rw [← sub_eq_zero, hsub, h]; ring)
  have hsM : sin M ≠ 0 := fun h => hne (by rw [← sub_eq_zero, hsub, h]; ring)
  have hsplit : |c| * |sin θk| / (n * |cos θ - cos θk|) ≤
      |c| * (|cos M| / |sin M|) / (2 * n) + |c| * (|cos P| / |sin P|) / (2 * n) := by
    have hP' : 0 < |sin P| := abs_pos.2 hsP; have hM' : 0 < |sin M| := abs_pos.2 hsM
    rw [hsub, show sin θk = sin P * cos M - cos P * sin M by rw [← sin_sub]; congr 1; dsimp [M, P]; ring,
      show |(-2 : ℝ) * sin P * sin M| = 2 * |sin P| * |sin M| by rw [abs_mul, abs_mul]; norm_num,
      show |c| * (|cos M| / |sin M|) / (2 * n) + |c| * (|cos P| / |sin P|) / (2 * n) =
        |c| * (|sin P| * |cos M| + |cos P| * |sin M|) / (n * (2 * |sin P| * |sin M|)) by field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by rw [← abs_mul, ← abs_mul]; exact abs_sub _ _) (abs_nonneg c)) (by positivity)
  refine hsplit.trans (add_le_add ?_ ?_)
  · have hcM : |c| ≤ 2 * n * |M| := by
      rw [show c = cos (n * θk + 2 * n * M) by dsimp [c, M]; congr 1; ring, cos_add, hcosk, zero_mul, zero_sub, abs_neg, abs_mul]
      exact (mul_le_mul hsink abs_sin_le_abs (abs_nonneg _) (by norm_num)).trans_eq (by rw [one_mul, abs_mul, abs_mul]; norm_num)
    refine (term_bd hn (fun h => hsM (by rw [h, sin_zero])) (abs_le.2 ⟨by dsimp [M]; linarith, by dsimp [M]; linarith⟩) (abs_cos_le_one _) hcM).trans_eq (congrArg fdist ?_)
    rw [show (2 : ℝ) * n * |M| / π = |2 * n * M / π| by
      rw [abs_div ((2 : ℝ) * n * M) π, abs_mul ((2 : ℝ) * n) M, abs_of_pos hpi, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]]
    congr 1; push_cast; dsimp [s, M, θk]; field_simp; ring
  · have hcP : |c| ≤ |sin (2 * n * P)| := by
      rw [show c = cos (2 * n * P - n * θk) by dsimp [c, P]; congr 1; ring, cos_sub, hcosk, mul_zero, zero_add, abs_mul]
      exact (mul_le_mul_of_nonneg_left hsink (abs_nonneg _)).trans_eq (mul_one _)
    have hP0 : 0 < P := by dsimp [P]; linarith
    have hPπ : P < π := by dsimp [P]; linarith
    have heP : s + m + 1 = 2 * n * P / π := by dsimp [s, P, θk]; field_simp; ring
    unfold j2; split_ifs with hcase
    · have hPle : P ≤ π / 2 := by rw [heP, div_le_iff₀ hpi] at hcase; nlinarith
      have hcP' : |c| ≤ 2 * n * |P| := by rw [abs_of_pos hP0]; exact hcP.trans (by simpa [abs_of_pos (show (0 : ℝ) < 2 * n * P by positivity)] using abs_sin_le_abs (x := 2 * n * P))
      refine (term_bd hn hP0.ne' (by rwa [abs_of_pos hP0]) (abs_cos_le_one _) hcP').trans_eq (congrArg fdist ?_)
      rw [abs_of_pos hP0, show s - ((-((m : ℤ) + 1) : ℤ) : ℝ) = 2 * n * P / π by push_cast; dsimp [s, P, θk]; field_simp; ring, abs_of_pos (by positivity)]
    · rw [not_le, heP, lt_div_iff₀ hpi] at hcase
      set Q := π - P
      have hQ0 : 0 < Q := by dsimp [Q]; linarith
      have hPQ : P = π - Q := by dsimp [Q]; ring
      have hsin2 : |sin (2 * n * P)| = |sin (2 * n * Q)| := by
        rw [hPQ, show (2 : ℝ) * n * (π - Q) = 2 * n * π - 2 * n * Q by ring, sin_sub,
          show sin (2 * n * π) = 0 by have := sin_nat_mul_pi (2 * n); push_cast at this; linarith,
          show cos (2 * n * π) = 1 by rw [show (2 : ℝ) * n * π = n * (2 * π) by ring]; exact cos_nat_mul_two_pi n,
          zero_mul, one_mul, zero_sub, abs_neg]
      have hcQ : |c| ≤ 2 * n * |Q| := by rw [abs_of_pos hQ0]; exact (hcP.trans_eq hsin2).trans (by simpa [abs_of_pos (show (0 : ℝ) < 2 * n * Q by positivity)] using abs_sin_le_abs (x := 2 * n * Q))
      rw [show |cos P| = |cos Q| by rw [hPQ, cos_pi_sub, abs_neg], show |sin P| = |sin Q| by rw [hPQ, sin_pi_sub]]
      refine (term_bd hn hQ0.ne' (by rw [abs_of_pos hQ0]; dsimp [Q]; nlinarith) (abs_cos_le_one _) hcQ).trans_eq (congrArg fdist ?_)
      rw [abs_of_pos hQ0, show s - ((2 * (n : ℤ) - 1 - m : ℤ) : ℝ) = -(2 * n * Q / π) by push_cast; dsimp [s, Q, P, θk]; field_simp; ring, abs_neg, abs_of_pos (by positivity)]

private lemma basis_formula {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x)
    (hT : ∀ j, (Chebyshev.T ℝ (n : ℤ)).eval (x j) = 0) (y : ℝ) (hy : ∀ j, y ≠ x j) (k : Fin n) :
    (Lagrange.basis univ x k).eval y = (Chebyshev.T ℝ (n : ℤ)).eval y / ((y - x k) * (derivative (Chebyshev.T ℝ (n : ℤ))).eval (x k)) := by
  have hdeg : (Chebyshev.T ℝ (n : ℤ)).degree = n := by rw [Chebyshev.degree_T ℝ]; simp
  have hne : Chebyshev.T ℝ (n : ℤ) ≠ 0 := fun h => by rw [h, degree_zero] at hdeg; exact WithBot.bot_ne_coe hdeg
  have hlc : (Chebyshev.T ℝ (n : ℤ)).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hne
  have hfac : Chebyshev.T ℝ (n : ℤ) = C (Chebyshev.T ℝ (n : ℤ)).leadingCoeff * Lagrange.nodal univ x := by
    refine eq_of_degree_sub_lt_of_eval_finset_eq (univ.image x) ?_ fun z hz => ?_
    · rw [card_image_of_injective _ hx, card_univ, Fintype.card_fin]
      exact (degree_sub_lt_left (by rw [degree_C_mul hlc, Lagrange.degree_nodal, hdeg, card_univ, Fintype.card_fin]) hne
        (by rw [leadingCoeff_mul, leadingCoeff_C, Lagrange.nodal_monic.leadingCoeff, mul_one])).trans_eq hdeg
    · obtain ⟨j, -, rfl⟩ := mem_image.1 hz
      rw [hT j, eval_mul, eval_C, Lagrange.eval_nodal_at_node (mem_univ j), mul_zero]
  set a := (Chebyshev.T ℝ (n : ℤ)).leadingCoeff
  rw [hfac, derivative_mul, derivative_C, zero_mul, zero_add]
  simp only [eval_mul, eval_C]
  rw [Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ k), Lagrange.eval_nodal, Lagrange.eval_nodal,
    ← mul_prod_erase univ (fun i => y - x i) (mem_univ k), Lagrange.basis, eval_prod]
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
  rw [prod_mul_distrib, prod_inv_distrib]
  have hy' : y - x k ≠ 0 := sub_ne_zero.2 (hy k)
  have hp : ∏ i ∈ univ.erase k, (x k - x i) ≠ 0 := prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 fun h => ne_of_mem_erase hi (hx h).symm
  field_simp

theorem main_bound (n : ℕ) (x : Fin n → ℝ) (hn : 1 ≤ n) (hx : IsChebyshevNodes x) :
    lebesgueConstant x < 2 / π * log n + 3 := by
  obtain ⟨⟨hmono, hIcc⟩, hT⟩ := hx
  have hinj := hmono.injective; have hpi := pi_pos; have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ log n := log_nonneg hn'
  have hnode : ∀ k, ∃ m < n, x k = cos ((2 * m + 1) * π / (2 * n)) := fun k => by
    have hc := cos_arccos (hIcc k).1 (hIcc k).2; set θ := arccos (x k)
    have hTk := hT k; rw [← hc, Chebyshev.T_real_cos] at hTk
    obtain ⟨j, hj⟩ := cos_eq_zero_iff.1 hTk; push_cast at hj
    have h0 : 0 ≤ (n : ℝ) * θ := mul_nonneg (by positivity) (arccos_nonneg _)
    have h1 : (n : ℝ) * θ ≤ n * π := mul_le_mul_of_nonneg_left (arccos_le_pi _) (by positivity)
    have hj0 : (-1 : ℤ) < j := by exact_mod_cast (by by_contra! h; have := mul_neg_of_neg_of_pos (by linarith : (2 : ℝ) * j + 1 < 0) hpi; linarith : (-1 : ℝ) < j)
    have hjn : j < (n : ℤ) := by exact_mod_cast (by nlinarith : (j : ℝ) < n)
    refine ⟨j.toNat, by omega, ?_⟩
    have e : ((j.toNat : ℕ) : ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ j)
    rw [e, ← hc]; congr 1; rw [eq_div_iff (by positivity)]; linarith
  choose m hm using hnode
  have hminj : Function.Injective m := fun k l h => hinj (by rw [(hm k).2, (hm l).2, h])
  have hbound : ∀ y ∈ Set.Icc (-1 : ℝ) 1, lebesgueFunction x y ≤ 2 + (2 / π) * (1 + log n) := fun y hy => by
    by_cases hnd : ∃ j, y = x j
    · obtain ⟨j, rfl⟩ := hnd
      have h1 : lebesgueFunction x (x j) = 1 := by
        unfold lebesgueFunction; rw [sum_eq_single j]
        · rw [Lagrange.eval_basis_self hinj.injOn (mem_univ j), abs_one]
        · intro k _ hk; rw [Lagrange.eval_basis_of_ne hk (mem_univ j), abs_zero]
        · exact fun h => absurd (mem_univ j) h
      rw [h1]; linarith [show 0 ≤ (2 / π) * (1 + log n) by positivity]
    · rw [not_exists] at hnd
      have hyc := cos_arccos hy.1 hy.2; set θ := arccos y; set s := n * θ / π - 1 / 2
      have hterm (k : Fin n) : |(Lagrange.basis univ x k).eval y| ≤ fdist |s - ((m k : ℤ) : ℝ)| + fdist |s - j2 n (m k) s| := by
        set θk := (2 * (m k : ℝ) + 1) * π / (2 * n)
        have hxk : x k = cos θk := (hm k).2
        have hmk : (m k : ℝ) + 1 ≤ n := by exact_mod_cast (hm k).1
        have hsθk : 0 < sin θk := sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ (by positivity)).2 (by nlinarith))
        have hcosk : cos (n * θk) = 0 := cos_eq_zero_iff.2 ⟨m k, by dsimp [θk]; push_cast; field_simp⟩
        have hsin1 : |sin (n * θk)| = 1 := by
          have := sin_sq_add_cos_sq (n * θk); rw [hcosk] at this
          rw [← pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero, sq_abs]; linarith
        have hd : (derivative (Chebyshev.T ℝ (n : ℤ))).eval (x k) * sin θk = n * sin (n * θk) := by
          rw [hxk]
          have h1 : HasDerivAt (fun φ => (Chebyshev.T ℝ (n : ℤ)).eval (cos φ)) ((derivative (Chebyshev.T ℝ (n : ℤ))).eval (cos θk) * (-sin θk)) θk :=
            ((Chebyshev.T ℝ (n : ℤ)).hasDerivAt (cos θk)).comp θk (hasDerivAt_cos θk)
          have h2 := ((hasDerivAt_id' θk).const_mul (n : ℝ)).cos
          rw [show (fun φ => (Chebyshev.T ℝ (n : ℤ)).eval (cos φ)) = fun φ => cos ((n : ℝ) * φ) from funext fun φ => by rw [Chebyshev.T_real_cos]; push_cast; rfl] at h1
          linarith [h1.unique h2]
        set D := (derivative (Chebyshev.T ℝ (n : ℤ))).eval (x k)
        have hnD : (n : ℝ) = |D| * |sin θk| := by rw [← abs_mul, hd, abs_mul, hsin1, mul_one, abs_of_nonneg (by positivity)]
        have hD0 : |D| ≠ 0 := fun h => by rw [h, zero_mul] at hnD; linarith
        have hTy : (Chebyshev.T ℝ (n : ℤ)).eval y = cos (n * θ) := by rw [← hyc, Chebyshev.T_real_cos]; push_cast; rfl
        rw [basis_formula x hinj hT y hnd k, hTy]
        have hy0 : |y - x k| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 (hnd k))
        have hs0 : |sin θk| ≠ 0 := abs_ne_zero.2 hsθk.ne'
        rw [show |cos (n * θ) / ((y - x k) * D)| = |cos (n * θ)| * |sin θk| / (n * |cos θ - cos θk|) by rw [hnD, hyc, ← hxk, abs_div, abs_mul]; field_simp]
        simpa [θ, θk, s] using per_term hn (hm k).1 (arccos_nonneg y) (arccos_le_pi y) (by rw [hyc, ← hxk]; exact hnd k)
      have hθ0 : 0 ≤ θ := arccos_nonneg y
      have hs0 : -1 / 2 ≤ s := by dsimp [s]; linarith [show 0 ≤ n * θ / π by positivity]
      have hs1 : s ≤ n - 1 / 2 := by
        dsimp [s]; have : n * θ / π ≤ n := (div_le_iff₀ hpi).2 (mul_le_mul_of_nonneg_left (arccos_le_pi y) (by positivity)); linarith
      let f1 (k : Fin n) : ℤ := m k; let f2 (k : Fin n) : ℤ := j2 n (m k) s
      have hf1 : Function.Injective f1 := fun _ _ h => hminj (by dsimp [f1] at h; exact_mod_cast h)
      have hf2 : Function.Injective f2 := fun k l h => hminj (by
        have := (hm k).1; have := (hm l).1; dsimp [f2, j2] at h; split_ifs at h <;> omega)
      have hdisj : Disjoint (univ.image f1) (univ.image f2) := disjoint_left.2 fun j hj1 hj2 => by
        obtain ⟨k, -, rfl⟩ := mem_image.1 hj1; obtain ⟨l, -, hl⟩ := mem_image.1 hj2
        have := (hm k).1; have := (hm l).1; dsimp [f1, f2, j2] at hl; split_ifs at hl <;> omega
      have hwin : ∀ j ∈ univ.image f1 ∪ univ.image f2, |s - j| ≤ n := fun j hj => by
        rcases mem_union.1 hj with hj | hj <;> (obtain ⟨k, -, rfl⟩ := mem_image.1 hj; have : (m k : ℝ) + 1 ≤ n := by exact_mod_cast (hm k).1)
        · dsimp [f1]; push_cast; exact abs_le.2 ⟨by linarith, by linarith⟩
        · dsimp [f2, j2]; split_ifs with hc <;> (push_cast; exact abs_le.2 ⟨by linarith, by linarith⟩)
      calc lebesgueFunction x y ≤ ∑ k, (fdist |s - ((f1 k : ℤ) : ℝ)| + fdist |s - f2 k|) := sum_le_sum fun k _ => hterm k
        _ = ∑ j ∈ univ.image f1 ∪ univ.image f2, fdist |s - j| := by
            rw [sum_add_distrib, sum_union hdisj, sum_image fun _ _ _ _ h => hf1 h, sum_image fun _ _ _ _ h => hf2 h]
        _ ≤ 2 + (2 / π) * (1 + log n) := window_sum s n _ hwin
  have hle : lebesgueConstant x ≤ 2 + (2 / π) * (1 + log n) := by
    apply csSup_le ((Set.nonempty_Icc.2 (by norm_num)).image _)
    rintro _ ⟨y, hy, rfl⟩; exact hbound y hy
  have h2 : 2 / π < 1 := (div_lt_one hpi).2 (by linarith [pi_gt_three])
  linarith [show 2 + (2 / π) * (1 + log n) = 2 / π * log n + (2 + 2 / π) by ring]

end OMA.E1129

theorem OMA.solution : type_of% @Erdos1129.erdos_1129.variants.chebyshev_upper_bound :=
  ⟨3, OMA.E1129.main_bound⟩
