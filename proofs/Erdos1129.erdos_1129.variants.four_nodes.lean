import FormalConjectures.ErdosProblems.«1129»

open Erdos1129

namespace OMA.E1129

private lemma four_coords (x : Fin 4 → ℝ) : x = ![x 0, x 1, x 2, x 3] := funext fun i => by fin_cases i <;> rfl
private lemma four_strict {a b : ℝ} (ha : -1 < a) (hab : a < b) (hb : b < 1) : StrictMono (![(-1 : ℝ), a, b, 1] : Fin 4 → ℝ) :=
  fun i j hij => by fin_cases i <;> fin_cases j <;> norm_num at * <;> linarith
private lemma four_le_const (x : Fin 4 → ℝ) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) : lebesgueFunction x z ≤ lebesgueConstant x :=
  le_csSup (isCompact_Icc.image (by unfold lebesgueFunction; fun_prop)).bddAbove ⟨z, hz, rfl⟩

private noncomputable def vals (a b z : ℝ) : Fin 4 → ℝ :=
  ![(z - a) * (z - b) * (1 - z) / (2 * (1 + a) * (1 + b)),
    (1 - z ^ 2) * (b - z) / ((b - a) * (1 - a ^ 2)),
    (1 - z ^ 2) * (z - a) / ((b - a) * (1 - b ^ 2)),
    (z - a) * (z - b) * (z + 1) / (2 * (1 - a) * (1 - b))]

private lemma eval_can (a b z : ℝ) (ha : -1 < a) (hab : a < b) (hb : b < 1) (i : Fin 4) :
    (Lagrange.basis Finset.univ (![(-1 : ℝ), a, b, 1] : Fin 4 → ℝ) i).eval z = vals a b z i := by
  have hev : (Lagrange.basis Finset.univ (![(-1 : ℝ), a, b, 1] : Fin 4 → ℝ) i).eval z =
      ∏ j ∈ Finset.univ.erase i, (z - (![(-1 : ℝ), a, b, 1] : Fin 4 → ℝ) j) / ((![(-1 : ℝ), a, b, 1] : Fin 4 → ℝ) i - (![(-1 : ℝ), a, b, 1] : Fin 4 → ℝ) j) := by
    simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    exact Finset.prod_congr rfl fun _ _ => (div_eq_inv_mul _ _).symm
  rw [hev, show Finset.univ.erase i = Finset.univ.filter (· ≠ i) by ext; simp, Finset.prod_filter, Fin.prod_univ_four]
  have ha₁ : 0 < 1 - a := by linarith
  have ha₂ : 0 < 1 + a := by linarith
  have hb₁ : 0 < 1 - b := by linarith
  have hb₂ : 0 < 1 + b := by linarith
  have hsqA : 1 - a ^ 2 ≠ 0 := by nlinarith [mul_pos ha₁ ha₂]
  have hsqB : 1 - b ^ 2 ≠ 0 := by nlinarith [mul_pos hb₁ hb₂]
  fin_cases i <;> norm_num [vals, Fin.ext_iff, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    field_simp (disch := first | assumption | positivity | linarith) <;> ring

private lemma pieces (a b z : ℝ) (ha : -1 < a) (hab : a < b) (hb : b < 1) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    (z ≤ a → lebesgueFunction ![(-1 : ℝ), a, b, 1] z = 1 + 2 * ((1 - z ^ 2) * (a - z) / ((b - a) * (1 - b ^ 2)))) ∧
    (a ≤ z → z ≤ b → lebesgueFunction ![(-1 : ℝ), a, b, 1] z = 1 + 2 * ((z - a) * (b - z) * (1 + a * b + (a + b) * z) / ((1 - a ^ 2) * (1 - b ^ 2)))) ∧
    (b ≤ z → lebesgueFunction ![(-1 : ℝ), a, b, 1] z = 1 + 2 * ((1 - z ^ 2) * (z - b) / ((b - a) * (1 - a ^ 2)))) := by
  let A := vals a b z 0; let B := vals a b z 1; let C := vals a b z 2; let D := vals a b z 3
  have hsum : A + B + C + D = 1 := by
    have h := congrArg (Polynomial.eval z) (Lagrange.sum_basis (four_strict ha hab hb).injective.injOn Finset.univ_nonempty)
    simpa only [Polynomial.eval_add, Polynomial.eval_one, Fin.sum_univ_four, eval_can a b z ha hab hb] using h
  have hl : -1 ≤ z := hz.1; have hr : z ≤ 1 := hz.2
  have hzsq : 0 ≤ 1 - z ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ 1 - z by linarith) (show 0 ≤ 1 + z by linarith)]
  have ha₁ : 0 < 1 - a := by linarith
  have ha₂ : 0 < 1 + a := by linarith
  have hb₁ : 0 < 1 - b := by linarith
  have hb₂ : 0 < 1 + b := by linarith
  have hasq : 0 < 1 - a ^ 2 := by nlinarith [mul_pos ha₁ ha₂]
  have hbsq : 0 < 1 - b ^ 2 := by nlinarith [mul_pos hb₁ hb₂]
  have hg : 0 < b - a := sub_pos.2 hab
  have hBpos (h : z ≤ b) : 0 ≤ B := div_nonneg (mul_nonneg hzsq (sub_nonneg.2 h)) (mul_nonneg hg.le hasq.le)
  have hCpos (h : a ≤ z) : 0 ≤ C := div_nonneg (mul_nonneg hzsq (sub_nonneg.2 h)) (mul_nonneg hg.le hbsq.le)
  have hApos (h : 0 ≤ (z - a) * (z - b)) : 0 ≤ A := div_nonneg (mul_nonneg h (by linarith)) (by positivity)
  have hDpos (h : 0 ≤ (z - a) * (z - b)) : 0 ≤ D := div_nonneg (mul_nonneg h (by linarith)) (by positivity)
  have habs : lebesgueFunction ![(-1 : ℝ), a, b, 1] z = |A| + |B| + |C| + |D| := by
    unfold lebesgueFunction; simp only [eval_can a b z ha hab hb, Fin.sum_univ_four]; rfl
  rw [habs]; refine ⟨fun h => ?_, fun hza hzb => ?_, fun h => ?_⟩
  · have hp : 0 ≤ (z - a) * (z - b) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hC : C = -((1 - z ^ 2) * (a - z) / ((b - a) * (1 - b ^ 2))) := by
      change (1 - z ^ 2) * (z - a) / ((b - a) * (1 - b ^ 2)) = _; rw [show z - a = -(a - z) by ring, mul_neg, neg_div]
    rw [abs_of_nonneg (hApos hp), abs_of_nonneg (hBpos (by linarith)), abs_of_nonpos (hC ▸ neg_nonpos.2 (div_nonneg (mul_nonneg hzsq (by linarith)) (by positivity))), abs_of_nonneg (hDpos hp)]
    linarith only [hsum, hC]
  · have hp : (z - a) * (z - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hA : A ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hp (by linarith)) (by positivity)
    have hD : D ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hp (by linarith)) (by positivity)
    have hAD : A + D = -((z - a) * (b - z) * (1 + a * b + (a + b) * z) / ((1 - a ^ 2) * (1 - b ^ 2))) := by
      change (z - a) * (z - b) * (1 - z) / (2 * (1 + a) * (1 + b)) + (z - a) * (z - b) * (z + 1) / (2 * (1 - a) * (1 - b)) = _
      have h1 : (1 - a ^ 2) * (1 - b ^ 2) = (1 - a) * (1 + a) * (1 - b) * (1 + b) := by ring
      rw [h1]; field_simp [ha₁.ne', ha₂.ne', hb₁.ne', hb₂.ne']; ring
    rw [abs_of_nonpos hA, abs_of_nonneg (hBpos hzb), abs_of_nonneg (hCpos hza), abs_of_nonpos hD]; linarith only [hsum, hAD]
  · have hp : 0 ≤ (z - a) * (z - b) := mul_nonneg (by linarith) (by linarith)
    have hB : B = -((1 - z ^ 2) * (z - b) / ((b - a) * (1 - a ^ 2))) := by
      change (1 - z ^ 2) * (b - z) / ((b - a) * (1 - a ^ 2)) = _; rw [show b - z = -(z - b) by ring, mul_neg, neg_div]
    rw [abs_of_nonneg (hApos hp), abs_of_nonpos (hB ▸ neg_nonpos.2 (div_nonneg (mul_nonneg hzsq (by linarith)) (by positivity))), abs_of_nonneg (hCpos (by linarith)), abs_of_nonneg (hDpos hp)]
    linarith only [hsum, hB]

private noncomputable def prof (t z : ℝ) : ℝ := (1 - z ^ 2) * (z - t)

private lemma outer_loc {t : ℝ} (ht : 0 < t) (hroot : 25 * t ^ 6 + 17 * t ^ 4 + 2 * t ^ 2 - 1 = 0) :
    ∃ s : ℝ, t < s ∧ s < 1 ∧ prof t s = 2 * t ^ 3 ∧ ∀ z ≥ t, prof t z ≤ 2 * t ^ 3 := by
  let s := t * (4 + 9 * t ^ 2) / (3 + t ^ 2); have hden : 0 < 3 + t ^ 2 := by positivity
  have hlin : (3 + t ^ 2) * s = t * (4 + 9 * t ^ 2) := by dsimp [s]; field_simp
  have hcrit : 3 * s ^ 2 - 2 * t * s - 1 = 0 := by
    have h : (3 * s ^ 2 - 2 * t * s - 1) * (3 + t ^ 2) ^ 2 = 9 * (25 * t ^ 6 + 17 * t ^ 4 + 2 * t ^ 2 - 1) := by dsimp [s]; field_simp; ring
    rw [hroot, mul_zero] at h; exact (mul_eq_zero.1 h).resolve_right (pow_ne_zero _ hden.ne')
  have hts : t < s := (lt_div_iff₀ hden).2 (by nlinarith [mul_pos ht (by positivity : 0 < 1 + 8 * t ^ 2)])
  have hmax : prof t s = 2 * t ^ 3 := by
    rw [show prof t s = 2 / 9 * ((3 + t ^ 2) * s - 4 * t) - (3 * s ^ 2 - 2 * t * s - 1) * (3 * s - t) / 9 by unfold prof; ring, hcrit, hlin]; ring
  have hs1 : s < 1 := by
    have hp : 0 < (1 - s ^ 2) * (s - t) := by change 0 < prof t s; rw [hmax]; positivity
    have hsq : 0 < 1 - s ^ 2 := by by_contra! hno; exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hno (by linarith))) hp
    nlinarith [sq_nonneg (s - 1)]
  refine ⟨s, hts, hs1, hmax, fun z hz => ?_⟩
  have heq : prof t s - prof t z = (z - s) ^ 2 * (z + 2 * s - t) + (z - s) * (3 * s ^ 2 - 2 * t * s - 1) := by unfold prof; ring
  rw [hmax, hcrit, mul_zero, add_zero] at heq; linarith [mul_nonneg (sq_nonneg (z - s)) (show 0 ≤ z + 2 * s - t by linarith)]

private lemma tgt_out {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 2) : (1 + t ^ 2) / (1 - t ^ 2) = 1 + (2 * t ^ 3) / (t * (1 - t ^ 2)) := by
  have hd : 1 - t ^ 2 ≠ 0 := by nlinarith [mul_pos ht (show 0 < 1 - t by linarith)]
  field_simp [ht.ne', hd]; ring

private lemma tgt_in {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 2) : (1 + t ^ 2) / (1 - t ^ 2) = 1 + 2 * (t ^ 2 / (1 - t ^ 2)) := by
  have hd : 1 - t ^ 2 ≠ 0 := by nlinarith [mul_pos ht (show 0 < 1 - t by linarith)]
  field_simp [hd]; ring

private lemma hgap (u g d : ℝ) (hg : 0 < g) (hd : 0 < d) : 2 * (u / ((2 * g) * d)) = u / (g * d) := by field_simp [hg.ne', hd.ne']

private lemma sym_val {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 2) (hupper : ∀ z ≥ t, prof t z ≤ 2 * t ^ 3) :
    lebesgueConstant (![(-1 : ℝ), -t, t, 1] : Fin 4 → ℝ) = (1 + t ^ 2) / (1 - t ^ 2) := by
  have htden : 0 < 1 - t ^ 2 := by nlinarith [mul_pos ht (show 0 < 1 - t by linarith)]
  have hmid (z : ℝ) (hz : z ∈ Set.Icc (-1 : ℝ) 1) (ha : -t ≤ z) (hb : z ≤ t) :
      lebesgueFunction ![(-1 : ℝ), -t, t, 1] z = 1 + 2 * ((t ^ 2 - z ^ 2) / (1 - t ^ 2)) := by
    rw [(pieces (-t) t z (by linarith) (by linarith) (by linarith) hz).2.1 ha hb, neg_sq]; field_simp [htden.ne']; ring
  refine le_antisymm (csSup_le ⟨_, 0, by norm_num, rfl⟩ ?_) ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hl, _, hr⟩ := pieces (-t) t z (by linarith) (by linarith) (by linarith) hz
    by_cases ha : z < -t
    · rw [hl ha.le, show t - -t = 2 * t by ring, show (1 - z ^ 2) * (-t - z) = prof t (-z) by unfold prof; ring,
        hgap _ _ _ ht htden, tgt_out ht ht']
      linarith only [div_le_div_of_nonneg_right (hupper (-z) (by linarith)) (mul_nonneg ht.le htden.le)]
    · by_cases hb : t < z
      · rw [hr hb.le, neg_sq, show t - -t = 2 * t by ring, hgap _ _ _ ht htden, tgt_out ht ht']
        change 1 + prof t z / _ ≤ _
        linarith only [div_le_div_of_nonneg_right (hupper z hb.le) (mul_nonneg ht.le htden.le)]
      · rw [hmid z hz (le_of_not_gt ha) (le_of_not_gt hb), tgt_in ht ht']
        linarith [div_le_div_of_nonneg_right (show t ^ 2 - z ^ 2 ≤ t ^ 2 by linarith [sq_nonneg z]) htden.le]
  · rw [← show lebesgueFunction ![(-1 : ℝ), -t, t, 1] 0 = (1 + t ^ 2) / (1 - t ^ 2) by rw [hmid 0 (by norm_num) (by linarith) ht.le, tgt_in ht ht']; simp]
    exact four_le_const _ (by norm_num)

private lemma outer_cmp {t g s a b : ℝ} (ht : 0 < t) (ht' : t < 1 / 2) (hg : 0 < g) (hgt : g < t)
    (hst : t < s) (hs : s < 1) (ha : -t < a) (hb₁ : g ≤ b) (hb₂ : b < 1) :
    prof t s / (t * (1 - t ^ 2)) < (1 - s ^ 2) * (s + a) / (g * (1 - b ^ 2)) := by
  have hsp : 0 < 1 - s ^ 2 := by nlinarith [mul_pos (ht.trans hst) (show 0 < 1 - s by linarith)]
  have hbp : 0 < 1 - b ^ 2 := by nlinarith [mul_pos (hg.trans_le hb₁) (show 0 < 1 - b by linarith)]
  have htp : 0 < 1 - t ^ 2 := by nlinarith [mul_pos ht (show 0 < 1 - t by linarith)]
  have hd_le : g * (1 - b ^ 2) ≤ t * (1 - t ^ 2) := calc
    g * (1 - b ^ 2) ≤ g * (1 - g ^ 2) := mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ hg.le hb₁ 2) 1) hg.le
    _ ≤ t * (1 - t ^ 2) := by
      have h₁ : t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ ht.le ht'.le 2
      have h₂ : g ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hg.le (hgt.trans ht').le 2
      have h₃ : t * g ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) := mul_le_mul ht'.le (hgt.trans ht').le hg.le (by norm_num)
      nlinarith only [mul_nonneg (sub_nonneg.2 hgt.le) (show 0 ≤ 1 - (t ^ 2 + t * g + g ^ 2) by nlinarith only [h₁, h₂, h₃])]
  exact (div_lt_div_iff₀ (mul_pos ht htp) (mul_pos hg hbp)).2 <|
    (mul_le_mul_of_nonneg_left hd_le (mul_nonneg hsp.le (sub_nonneg.2 hst.le))).trans_lt
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hsp) (mul_pos ht htp))

private lemma strict_cmp {t s a b : ℝ} (ha : -1 < a) (hab : a < b) (hb : b < 1)
    (ht : 0 < t) (ht' : t < 1 / 2) (hts : t < s) (hs : s < 1) (hmax : prof t s = 2 * t ^ 3)
    (hne : ¬ (a = -t ∧ b = t)) : (1 + t ^ 2) / (1 - t ^ 2) < lebesgueConstant (![(-1 : ℝ), a, b, 1] : Fin 4 → ℝ) := by
  let g := (b - a) / 2; have hg : 0 < g := by dsimp [g]; linarith
  have h2g : b - a = 2 * g := by dsimp [g]; ring
  by_cases hg_lt : g < t
  · by_cases hsum : 0 ≤ a + b
    · have hhigh : g ≤ b := by dsimp [g]; linarith
      have hz : -s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hbd : 0 < 1 - b ^ 2 := by nlinarith [mul_pos (hg.trans_le hhigh) (show 0 < 1 - b by linarith)]
      refine lt_of_lt_of_le ?_ (four_le_const _ hz)
      rw [(pieces a b (-s) ha hab hb hz).1 (by dsimp [g] at hg_lt; linarith), h2g, neg_sq,
        show a - -s = s + a by ring, hgap _ _ _ hg hbd, tgt_out ht ht', ← hmax]
      linarith only [outer_cmp ht ht' hg hg_lt hts hs (show -t < a by dsimp [g] at hg_lt; linarith) hhigh hb]
    · have hhigh : g ≤ -a := by dsimp [g]; linarith
      have hz : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hs.le⟩
      have had : 0 < 1 - a ^ 2 := by nlinarith [mul_pos (hg.trans_le hhigh) (show 0 < 1 + a by linarith)]
      have hrat := outer_cmp ht ht' hg hg_lt hts hs (show -t < -b by dsimp [g] at hg_lt; linarith) hhigh (by linarith : -a < 1)
      rw [neg_sq, show s + -b = s - b by ring] at hrat
      refine lt_of_lt_of_le ?_ (four_le_const _ hz)
      rw [(pieces a b s ha hab hb hz).2.2 (by dsimp [g] at hg_lt; linarith), h2g, hgap _ _ _ hg had, tgt_out ht ht', ← hmax]
      linarith only [hrat]
  · have htg : t ≤ g := le_of_not_gt hg_lt
    let h := (a + b) / 2; let u := 1 - g ^ 2; let d := (1 - a ^ 2) * (1 - b ^ 2); let p := g ^ 2 * (u + 3 * h ^ 2)
    have hh : h ∈ Set.Icc (-1 : ℝ) 1 := ⟨by dsimp [h]; linarith, by dsimp [h]; linarith⟩
    have he₁ : a = h - g := by dsimp [h, g]; ring
    have he₂ : b = h + g := by dsimp [h, g]; ring
    have hAn : 0 < 1 - a ^ 2 := by nlinarith [mul_pos (show 0 < 1 - a by linarith) (show 0 < 1 + a by linarith)]
    have hBn : 0 < 1 - b ^ 2 := by nlinarith [mul_pos (show 0 < 1 - b by linarith) (show 0 < 1 + b by linarith)]
    have hd : 0 < d := mul_pos hAn hBn
    have hv : 0 < u - h ^ 2 := by linarith [show (1 - a ^ 2) + (1 - b ^ 2) = 2 * (u - h ^ 2) by rw [he₁, he₂]; dsimp [u]; ring]
    have hu : 0 < u := by linarith [sq_nonneg h]
    have hd_bdd : d ≤ u ^ 2 := by
      have heq : d = (u - h ^ 2) ^ 2 - 4 * (g ^ 2 * h ^ 2) := by dsimp [d, u]; rw [he₁, he₂]; ring
      exact (by linarith [mul_nonneg (sq_nonneg g) (sq_nonneg h)] : d ≤ (u - h ^ 2) ^ 2).trans (pow_le_pow_left₀ hv.le (by linarith [sq_nonneg h]) 2)
    have hcross : g ^ 2 * d ≤ (g ^ 2 * u) * u := (mul_le_mul_of_nonneg_left hd_bdd (sq_nonneg g)).trans_eq (by ring)
    have htden : 0 < 1 - t ^ 2 := by nlinarith [mul_pos ht (show 0 < 1 - t by linarith)]
    have hcompare : t ^ 2 / (1 - t ^ 2) < p / d := by
      by_cases hgt' : t < g
      · refine lt_of_lt_of_le ((div_lt_div_iff₀ htden hu).2 (by have := pow_lt_pow_left₀ hgt' ht.le (by decide : 2 ≠ 0); dsimp [u]; nlinarith only [this]))
          ((div_le_div_iff₀ hu hd).2 (hcross.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg h]) (sq_nonneg g)) hu.le)))
      · have hshift' : h ≠ 0 := div_ne_zero (fun heq => hne ⟨by dsimp [g] at hgt' htg; linarith, by dsimp [g] at hgt' htg; linarith⟩) (by norm_num)
        have hrat' : g ^ 2 / u < p / d := (div_lt_div_iff₀ hu hd).2
          (hcross.trans_lt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by linarith [sq_pos_of_ne_zero hshift']) (by positivity)) hu))
        exact ((div_le_div_iff₀ htden hu).2 (by have := pow_le_pow_left₀ ht.le htg 2; dsimp [u]; nlinarith only [this])).trans_lt hrat'
    refine lt_of_lt_of_le ?_ (four_le_const _ hh)
    rw [(pieces a b h ha hab hb hh).2.1 (by dsimp [h]; linarith) (by dsimp [h]; linarith),
      show (h - a) * (b - h) * (1 + a * b + (a + b) * h) = p by dsimp [p, u]; rw [he₁, he₂]; ring, tgt_in ht ht']
    linarith only [hcompare]

end OMA.E1129

open Erdos1129 OMA.E1129 in
theorem OMA.solution : type_of% @Erdos1129.erdos_1129.variants.four_nodes := by
  intro t ht hroot
  have ht' : t < 1 / 2 := by
    by_contra! h
    have : (1 / 2 : ℝ) ^ 4 ≤ t ^ 4 := by gcongr
    nlinarith only [hroot, this, sq_nonneg t, pow_nonneg ht.le 6]
  obtain ⟨s, hts, hs, hsmax, hupper⟩ := outer_loc ht hroot
  have hVal := sym_val ht ht' hupper
  have hcan : IsCanonical (![(-1 : ℝ), -t, t, 1] : Fin 4 → ℝ) :=
    ⟨⟨four_strict (by linarith) (by linarith) (by linarith), fun i => by fin_cases i <;> norm_num [Set.mem_Icc] <;> constructor <;> linarith⟩, ⟨0, rfl⟩, ⟨3, rfl⟩⟩
  refine ⟨?_, hVal⟩; ext x
  change (IsCanonical x ∧ IsMinimiser x) ↔ x ∈ ({![(-1 : ℝ), -t, t, 1]} : Set (Fin 4 → ℝ))
  rw [Set.mem_singleton_iff]; constructor
  · rintro ⟨hx, hmin⟩
    have hA : x 0 = -1 := let ⟨i, hi⟩ := hx.2.1; le_antisymm (hi ▸ hx.1.1.monotone (Fin.zero_le i)) (hx.1.2 0).1
    have hD : x 3 = 1 := let ⟨i, hi⟩ := hx.2.2; le_antisymm (hx.1.2 3).2 (hi ▸ hx.1.1.monotone (by fin_cases i <;> decide))
    have hx' : x = ![(-1 : ℝ), x 1, x 2, 1] := (four_coords x).trans (by rw [hA, hD])
    have hcoords : x 1 = -t ∧ x 2 = t := by
      by_contra hc
      have hlt := strict_cmp (hA ▸ hx.1.1 (by decide : (0 : Fin 4) < 1)) (hx.1.1 (by decide)) (hD ▸ hx.1.1 (by decide : (2 : Fin 4) < 3)) ht ht' hts hs hsmax hc
      have hmin' := hmin.2 _ hcan.1; rw [hVal, hx'] at hmin'; exact (not_lt_of_ge hmin') hlt
    rw [hx', hcoords.1, hcoords.2]
  · rintro rfl; refine ⟨hcan, hcan.1, fun y hy => ?_⟩
    let r := (y 3 - y 0) / 2; let c := (y 3 + y 0) / 2; let z (i : Fin 4) := (y i - c) / r
    have hr : 0 < r := by dsimp [r]; linarith [hy.1 (by decide : (0 : Fin 4) < 3)]
    have hz : StrictMono z := fun _ _ hij => (div_lt_div_iff_of_pos_right hr).2 (sub_lt_sub_right (hy.1 hij) _)
    have hz0 : z 0 = -1 := (div_eq_iff hr.ne').2 (by dsimp [c, r]; ring)
    have hz3 : z 3 = 1 := (div_eq_iff hr.ne').2 (by dsimp [c, r]; ring)
    have hback : (fun i => r * z i + c) = y := funext fun _ => by dsimp [z]; field_simp; ring
    have hle : lebesgueConstant (![(-1 : ℝ), z 1, z 2, 1] : Fin 4 → ℝ) ≤ lebesgueConstant y := by
      have htuple : z = ![(-1 : ℝ), z 1, z 2, 1] := (four_coords z).trans (by rw [hz0, hz3])
      rw [← htuple]
      refine csSup_le ⟨_, 0, by norm_num, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      have haff : lebesgueFunction y (r * w + c) = lebesgueFunction z w := by
        rw [← hback]; simp only [lebesgueFunction_eq]
        have heq (u v : ℝ) : r * u + c - (r * v + c) = r * (u - v) := by ring
        simp_rw [heq, mul_div_mul_left _ _ hr.ne']
      rw [← haff]
      exact four_le_const y ⟨(hy.2 0).1.trans (by nlinarith [hw.1, show r * (-1 : ℝ) + c = y 0 by dsimp [r, c]; ring]),
        (show r * w + c ≤ y 3 by nlinarith [hw.2, show r * (1 : ℝ) + c = y 3 by dsimp [r, c]; ring]).trans (hy.2 3).2⟩
    refine le_trans ?_ hle
    by_cases h : z 1 = -t ∧ z 2 = t
    · rw [h.1, h.2]
    · rw [hVal]; exact (strict_cmp (hz0 ▸ hz (by decide : (0 : Fin 4) < 1)) (hz (by decide)) (hz3 ▸ hz (by decide : (2 : Fin 4) < 3)) ht ht' hts hs hsmax h).le
