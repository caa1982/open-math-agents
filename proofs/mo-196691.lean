import OMAStatements.S_mo_196691
import Mathlib

open OMA.S_mo_196691

open Polynomial

open Module LinearMap in
theorem hb_trace_restrict_pow {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) (μ : ℂ) (m : ℕ)
    (h : Set.MapsTo (f ^ m) (f.maxGenEigenspace μ) (f.maxGenEigenspace μ)) :
    trace ℂ _ ((f ^ m).restrict h) = μ ^ m * (finrank ℂ (f.maxGenEigenspace μ) : ℂ) := by
  have h1 : Set.MapsTo f (f.maxGenEigenspace μ) (f.maxGenEigenspace μ) :=
    f.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) μ
  have hn := f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ
  induction m with
  | zero =>
    have : (f ^ 0).restrict h = 1 := by ext; simp
    rw [this, LinearMap.trace_one]; simp
  | succ m ih =>
    have hm : Set.MapsTo (f ^ m) (f.maxGenEigenspace μ) (f.maxGenEigenspace μ) :=
      f.mapsTo_maxGenEigenspace_of_comm (Commute.pow_right (Commute.refl _) m) μ
    have : (f ^ (m + 1)).restrict h = ((f ^ m).restrict hm) ∘ₗ (f.restrict h1) := by
      ext x
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.restrict_coe_apply, pow_succ,
        Module.End.mul_apply]
      rfl
    rw [this, trace_comp_eq_mul_of_commute_of_isNilpotent μ _ hn, ih hm, pow_succ]
    · ring
    · ext x
      show (f ^ m) (f x) = f ((f ^ m) x)
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ, ← pow_succ']

open Module LinearMap in
theorem hb_trace_pow_end {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) (m : ℕ) :
    trace ℂ V (f ^ m) = (f.charpoly.roots.map (· ^ m)).sum := by
  classical
  have hds := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    f.independent_maxGenEigenspace (f.iSup_maxGenEigenspace_eq_top)
  have h_fin : {μ | f.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep f.independent_maxGenEigenspace
  have hf : ∀ μ, Set.MapsTo (f ^ m) (f.maxGenEigenspace μ) (f.maxGenEigenspace μ) := fun μ =>
    f.mapsTo_maxGenEigenspace_of_comm (Commute.pow_right (Commute.refl _) m) μ
  rw [trace_eq_sum_trace_restrict' hds h_fin hf, Finset.sum_multiset_map_count]
  simp_rw [hb_trace_restrict_pow, finrank_maxGenEigenspace_eq, Polynomial.count_roots]
  have hne : f.charpoly ≠ 0 := (LinearMap.charpoly_monic f).ne_zero
  have hs : h_fin.toFinset = f.charpoly.roots.toFinset := by
    ext μ
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Multiset.mem_toFinset,
      Polynomial.mem_roots hne, ne_eq]
    rw [← Submodule.finrank_eq_zero (R := ℂ), finrank_maxGenEigenspace_eq,
      Polynomial.rootMultiplicity_eq_zero_iff]
    tauto
  rw [hs]
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  rw [nsmul_eq_mul]; ring

theorem hb_trace_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    (A ^ m).trace = (A.charpoly.roots.map (· ^ m)).sum := by
  rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_pow, hb_trace_pow_end, Matrix.charpoly_toLin']

def hbS : ℕ → ℤ
  | 0 => 3
  | 1 => 0
  | 2 => 2
  | (m + 3) => hbS (m + 1) + hbS m

theorem hb_root_sums : ∀ m : ℕ,
    (((X ^ 3 - X - 1 : ℂ[X]).roots).map (· ^ m)).sum = (hbS m : ℂ) := by
  set q : ℂ[X] := X ^ 3 - X - 1 with hq
  have hqm : q.Monic := by
    rw [hq]; monicity!
  have hdeg : q.natDegree = 3 := by rw [hq]; compute_degree!
  have hsp : q.Splits := IsAlgClosed.splits q
  have hcard : Multiset.card q.roots = 3 := by
    rw [← hdeg]; exact hsp.natDegree_eq_card_roots.symm
  obtain ⟨a, b, c, hR⟩ := Multiset.card_eq_three.mp hcard
  have hprod : q = (X - C a) * (X - C b) * (X - C c) := by
    conv_lhs => rw [hsp.eq_prod_roots_of_monic hqm, hR]
    simp [mul_assoc]
  have hexp : (X - C a) * (X - C b) * (X - C c) =
      X ^ 3 - C (a + b + c) * X ^ 2 + C (a * b + b * c + c * a) * X - C (a * b * c) := by
    simp only [map_add, map_mul]; ring
  have h2 := congrArg (fun p => Polynomial.coeff p 2) (hprod.trans hexp)
  have h1 := congrArg (fun p => Polynomial.coeff p 1) (hprod.trans hexp)
  simp only [hq, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_one] at h2 h1
  norm_num at h2 h1
  have ra : a ^ 3 = a + 1 := by
    have : q.IsRoot a := by
      rw [hprod]; simp
    simp [hq] at this; linear_combination this
  have rb : b ^ 3 = b + 1 := by
    have : q.IsRoot b := by
      rw [hprod]; simp
    simp [hq] at this; linear_combination this
  have rc : c ^ 3 = c + 1 := by
    have : q.IsRoot c := by
      rw [hprod]; simp
    simp [hq] at this; linear_combination this
  have key : ∀ m : ℕ, a ^ m + b ^ m + c ^ m = (hbS m : ℂ) ∧
      a ^ (m + 1) + b ^ (m + 1) + c ^ (m + 1) = (hbS (m + 1) : ℂ) ∧
      a ^ (m + 2) + b ^ (m + 2) + c ^ (m + 2) = (hbS (m + 2) : ℂ) := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simp [hbS]; norm_num, by simp [hbS]; linear_combination h2, ?_⟩
      simp [hbS]; linear_combination (a + b + c) * h2 + 2 * h1
    | succ m ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      rw [show m + 1 + 2 = m + 3 by ring, hbS]; push_cast
      rw [← ih.1, ← ih.2.1]
      linear_combination a ^ m * ra + b ^ m * rb + c ^ m * rc
  intro m
  rw [hR]; simp [(key m).1.symm]; ring

theorem hb_trace (k : ℕ) (A : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ)
    (hA : A.charpoly = (X ^ 3 - X - 1) * (X - 1) ^ k) (m : ℕ) :
    (A ^ m).trace = hbS m + k := by
  set B := A.map (Int.castRingHom ℂ) with hB
  have hc : B.charpoly = (X ^ 3 - X - 1) * (X - C 1) ^ k := by
    rw [hB, Matrix.charpoly_map, hA]; simp
  have h1 := hb_trace_pow B m
  have hne : (X ^ 3 - X - 1 : ℂ[X]) ≠ 0 := by
    intro h; have := congrArg (Polynomial.natDegree) h
    rw [show (X ^ 3 - X - 1 : ℂ[X]).natDegree = 3 by compute_degree!] at this; simp at this
  rw [hc, Polynomial.roots_mul (mul_ne_zero hne (pow_ne_zero _ (X_sub_C_ne_zero 1))),
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.map_add, Multiset.sum_add,
    hb_root_sums] at h1
  rw [Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton,
    one_pow, nsmul_eq_mul, mul_one] at h1
  have h2 : (B ^ m).trace = (((A ^ m).trace : ℤ) : ℂ) := by
    rw [hB, ← Matrix.map_pow, Matrix.trace]; simp [Matrix.trace]
  rw [h2] at h1
  exact_mod_cast h1

section HBgen
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)

theorem hb_nn (hA : ∀ i j, 0 ≤ A i j) : ∀ m i j, 0 ≤ (A ^ m) i j := by
  intro m
  induction m with
  | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ m ih =>
    intro i j; rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun l _ => mul_nonneg (ih i l) (hA l j))

theorem hb_t1 (hA : ∀ i j, 0 ≤ A i j) (m : ℕ) (i j l : Fin n) :
    (A ^ m) i l * A l j ≤ (A ^ (m + 1)) i j := by
  rw [pow_succ, Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun x => (A ^ m) i x * A x j)
    (fun x _ => mul_nonneg (hb_nn A hA m i x) (hA x j)) (Finset.mem_univ l)

theorem hb_t2 (hA : ∀ i j, 0 ≤ A i j) (m : ℕ) (i j l l' : Fin n) (h : l ≠ l') :
    (A ^ m) i l * A l j + (A ^ m) i l' * A l' j ≤ (A ^ (m + 1)) i j := by
  rw [pow_succ, Matrix.mul_apply]
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => (A ^ m) i x * A x j)
    (Finset.subset_univ {l, l'}) (fun x _ _ => mul_nonneg (hb_nn A hA m i x) (hA x j))
  rwa [Finset.sum_pair h] at this

theorem hb_t1' (hA : ∀ i j, 0 ≤ A i j) (m : ℕ) (i j l : Fin n) :
    A i l * (A ^ m) l j ≤ (A ^ (m + 1)) i j := by
  rw [pow_succ', Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun x => A i x * (A ^ m) x j)
    (fun x _ => mul_nonneg (hA i x) (hb_nn A hA m x j)) (Finset.mem_univ l)

theorem hb_t2' (hA : ∀ i j, 0 ≤ A i j) (m : ℕ) (i j l l' : Fin n) (h : l ≠ l') :
    A i l * (A ^ m) l j + A i l' * (A ^ m) l' j ≤ (A ^ (m + 1)) i j := by
  rw [pow_succ', Matrix.mul_apply]
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => A i x * (A ^ m) x j)
    (Finset.subset_univ {l, l'}) (fun x _ _ => mul_nonneg (hA i x) (hb_nn A hA m x j))
  rwa [Finset.sum_pair h] at this

theorem hb_diag (hA : ∀ i j, 0 ≤ A i j) : ∀ m i, (A i i) ^ m ≤ (A ^ m) i i := by
  intro m
  induction m with
  | zero => intro i; simp
  | succ m ih =>
    intro i
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (ih i) (hA i i)).trans (hb_t1 A hA m i i i)

theorem hb_sq4 (hA : ∀ i j, 0 ≤ A i j) (i : Fin n) : ((A ^ 2) i i) ^ 2 ≤ (A ^ 4) i i := by
  rw [show A ^ 4 = A ^ 2 * A ^ 2 by rw [← pow_add], Matrix.mul_apply, sq]
  exact Finset.single_le_sum (f := fun x => (A ^ 2) i x * (A ^ 2) x i)
    (fun x _ => mul_nonneg (hb_nn A hA 2 i x) (hb_nn A hA 2 x i)) (Finset.mem_univ i)

theorem hb_a2 (hA : ∀ i j, 0 ≤ A i j) (i l : Fin n) (h : i ≠ l) :
    A i i * A i i + A i l * A l i ≤ (A ^ 2) i i := by
  have := hb_t2 A hA 1 i i i l h
  simpa using this

theorem hb_a3 (hA : ∀ i j, 0 ≤ A i j) (i : Fin n) :
    (A ^ 3) i i = ∑ l, ∑ j, A i j * A j l * A l i := by
  rw [pow_succ, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [sq, Matrix.mul_apply, Finset.sum_mul]

/-- no triangle through i forces (A^3) i i to be at most A i i -/
theorem hb_tri (hA : ∀ i j, 0 ≤ A i j) (hd : ∀ i, A i i = 0 ∨ A i i = 1)
    (hU : ∀ i l, A i i = 1 → l ≠ i → A i l * A l i = 0) (i : Fin n)
    (hi : A i i + 1 ≤ (A ^ 3) i i) :
    ∃ j l, j ≠ i ∧ l ≠ i ∧ l ≠ j ∧ 1 ≤ A i j ∧ 1 ≤ A j l ∧ 1 ≤ A l i := by
  by_contra hno
  push_neg at hno
  have key : ∀ l j, A i j * A j l * A l i ≤ if l = i then (if j = i then A i i else 0) else 0 := by
    intro l j
    have h0 := mul_nonneg (mul_nonneg (hA i j) (hA j l)) (hA l i)
    by_cases hli : l = i
    · subst hli
      by_cases hji : j = l
      · subst hji; simp only [if_true]
        rcases hd j with h | h <;> rw [h] <;> norm_num
      · simp only [if_true, hji, if_false]
        rcases hd l with h | h
        · rw [h]; simp
        · have := hU l j h hji
          nlinarith [hA l j, hA j l]
    · simp only [hli, if_false]
      by_cases hji : j = i
      · subst hji
        rcases hd j with h | h
        · rw [h]; simp
        · have := hU j l h hli
          nlinarith [hA j l, hA l j]
      · by_cases hlj : l = j
        · subst hlj
          rcases hd l with h | h
          · rw [h]; simp
          · have := hU l i h (Ne.symm hji)
            nlinarith [hA l i, hA i l]
        · by_cases h1 : 1 ≤ A i j
          · by_cases h2 : 1 ≤ A j l
            · have := hno j l hji hli hlj h1 h2
              have : A l i = 0 := by have := hA l i; omega
              rw [this]; simp
            · have : A j l = 0 := by have := hA j l; omega
              rw [this]; simp
          · have : A i j = 0 := by have := hA i j; omega
            rw [this]; simp
  have hle : (A ^ 3) i i ≤ A i i := by
    rw [hb_a3 A hA i]
    calc ∑ l, ∑ j, A i j * A j l * A l i
        ≤ ∑ l, ∑ j, (if l = i then (if j = i then A i i else 0) else 0) :=
          Finset.sum_le_sum (fun l _ => Finset.sum_le_sum (fun j _ => key l j))
      _ = A i i := by simp
  omega

theorem hb_emb (hA : ∀ i j, 0 ≤ A i j) (B : Matrix (Fin 3) (Fin 3) ℤ) (hB : ∀ u w, 0 ≤ B u w)
    (e : Fin 3 → Fin n) (he : Function.Injective e) (hBA : ∀ u w, B u w ≤ A (e u) (e w)) :
    ∀ m u w, (B ^ m) u w ≤ (A ^ m) (e u) (e w) := by
  intro m
  induction m with
  | zero =>
    intro u w
    rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    by_cases h : u = w
    · subst h; simp
    · rw [if_neg h, if_neg (fun h' => h (he h'))]
  | succ m ih =>
    intro u w
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    calc ∑ t, (B ^ m) u t * B t w ≤ ∑ t, (A ^ m) (e u) (e t) * A (e t) (e w) :=
          Finset.sum_le_sum (fun t _ => mul_le_mul (ih u t) (hBA t w) (hB t w)
            (hb_nn A hA m _ _))
      _ = ∑ l ∈ Finset.univ.image e, (A ^ m) (e u) l * A l (e w) := by
          rw [Finset.sum_image (fun x _ y _ h => he h)]
      _ ≤ ∑ l, (A ^ m) (e u) l * A l (e w) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun x _ _ => mul_nonneg (hb_nn A hA m _ _) (hA _ _))

theorem hb_row (v : Fin n) (h : ∀ u, u ≠ v → A v u = 0) : ∀ m w, w ≠ v → (A ^ m) v w = 0 := by
  intro m
  induction m with
  | zero => intro w hw; rw [pow_zero, Matrix.one_apply, if_neg (Ne.symm hw)]
  | succ m ih =>
    intro w hw
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun l _ => ?_)
    by_cases hl : l = v
    · subst hl; rw [ih w hw, mul_zero]
    · rw [h l hl, zero_mul]

end HBgen

def hbB0 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 1, 0, 1; 1, 0, 0]

theorem hbB0_cube : hbB0 ^ 3 = hbB0 + 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem hbB0_trace : ∀ m, (hbB0 ^ m).trace = hbS m ∧ (hbB0 ^ (m + 1)).trace = hbS (m + 1) ∧
    (hbB0 ^ (m + 2)).trace = hbS (m + 2) := by
  intro m
  induction m with
  | zero => refine ⟨rfl, rfl, rfl⟩
  | succ m ih =>
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    rw [show m + 1 + 2 = m + 3 by ring, hbS, pow_add, hbB0_cube, mul_add, mul_one,
      Matrix.trace_add, ← pow_succ, ih.1, ih.2.1]

theorem hb_rot (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i j, 0 ≤ A i j)
    (a b c p : Fin n) (hac : a ≠ c) (hap : a ≠ p)
    (hab : 1 ≤ A a b) (hbc : 1 ≤ A b c) (hca : 1 ≤ A c a) (ha : A a a = 1)
    (hp : 1 ≤ (A ^ 4) p p - A p p)
    (hE : ∑ i, ((A ^ 4) i i - A i i) = 2) (hEnn : ∀ i, 0 ≤ (A ^ 4) i i - A i i) : False := by
  have h1 := hb_t2 A hA 2 a a a c hac
  have h2 := hb_t1 A hA 1 a a a
  have h3 := hb_t1 A hA 1 a c b
  have h4 := hb_t2 A hA 3 a a a c hac
  have h5 := hb_t1 A hA 2 a c b
  have h6 := hb_t1 A hA 1 a b a
  simp only [pow_one, ha] at h2 h3 h6
  simp only [ha] at h1 h4
  have n2 := hb_nn A hA 2
  have n3 := hb_nn A hA 3
  have e2 : 1 ≤ (A ^ (1 + 1)) a c := by nlinarith
  have e1 : 1 ≤ (A ^ (1 + 1)) a b := by nlinarith
  have e3 : 2 ≤ (A ^ (2 + 1)) a a := by
    have : (1 : ℤ) ≤ (A ^ 2) a a := by simpa using h2
    have hh : 1 ≤ (A ^ 2) a c * A c a := by
      have := n2 a c; norm_num at e2; nlinarith
    linarith
  have e4 : 1 ≤ (A ^ (2 + 1)) a c := by
    have := n2 a b; norm_num at e1; nlinarith
  have e5 : 3 ≤ (A ^ (3 + 1)) a a := by
    have := n3 a c; norm_num at e3 e4; nlinarith
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (A ^ 4) i i - A i i)
    (Finset.subset_univ {a, p}) (fun x _ _ => hEnn x)
  rw [Finset.sum_pair hap, hE, ha] at hsum
  norm_num at e5
  linarith

theorem hb_noreal (k : ℕ) (hk : 1 ≤ k) : ¬ Realizes k := by
  rintro ⟨A, hA, ⟨M, hM⟩, hc⟩
  have htr := hb_trace k A hc
  have tr : ∀ m, ∑ i, (A ^ m) i i = hbS m + k := fun m => by
    rw [← htr m]; rfl
  have T1 : ∑ i, A i i = k := by have := tr 1; simp only [pow_one, hbS] at this; linarith
  have T2 := tr 2
  have T3 := tr 3
  have T4 := tr 4
  simp only [hbS] at T2 T3 T4
  norm_num at T2 T3 T4
  -- diagonal entries are 0 or 1
  have hE : ∑ i, ((A ^ 4) i i - A i i) = 2 := by rw [Finset.sum_sub_distrib]; linarith
  have hEnn : ∀ i, 0 ≤ (A ^ 4) i i - A i i := by
    intro i
    have h4 := hb_diag A hA 4 i
    have h0 := hA i i
    have : A i i ≤ A i i ^ 4 := by
      rcases eq_or_lt_of_le h0 with h | h
      · rw [← h]; norm_num
      · exact le_self_pow₀ (by omega) (by norm_num)
    linarith
  have hEle : ∀ i, (A ^ 4) i i - A i i ≤ 2 := by
    intro i; rw [← hE]
    exact Finset.single_le_sum (f := fun i => (A ^ 4) i i - A i i) (fun x _ => hEnn x)
      (Finset.mem_univ i)
  have hd : ∀ i, A i i = 0 ∨ A i i = 1 := by
    intro i
    have h1 := hb_diag A hA 4 i
    have h2 := hEle i
    have h0 := hA i i
    have : A i i ≤ 1 := by
      by_contra hc
      have hge : 2 ≤ A i i := by omega
      have h3 : (2 : ℤ) ^ 3 ≤ A i i ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
      have : A i i ^ 4 = A i i * A i i ^ 3 := by ring
      nlinarith
    omega
  have hU : ∀ i l, A i i = 1 → l ≠ i → A i l * A l i = 0 := by
    intro i l hi hl
    by_contra hne
    have hpos : 1 ≤ A i l * A l i := by
      have := mul_nonneg (hA i l) (hA l i); omega
    have h2 := hb_a2 A hA i l (Ne.symm hl)
    have h4 := hb_sq4 A hA i
    have h5 := hEle i
    rw [hi] at h2 h5
    nlinarith
  -- a 2-cycle
  have hF : ∑ i, ((A ^ 2) i i - A i i) = 2 := by rw [Finset.sum_sub_distrib]; linarith
  obtain ⟨p, hp⟩ : ∃ p, 1 ≤ (A ^ 2) p p - A p p := by
    by_contra h
    push_neg at h
    have : ∑ i, ((A ^ 2) i i - A i i) ≤ ∑ _i : Fin (k + 3), (0 : ℤ) :=
      Finset.sum_le_sum (fun i _ => by have := h i; omega)
    simp at this; linarith
  obtain ⟨q, hqp, hpq⟩ : ∃ q, q ≠ p ∧ 1 ≤ A p q * A q p := by
    by_contra h
    push_neg at h
    have hz : ∀ l, l ≠ p → A p l * A l p = 0 := by
      intro l hl; have := h l hl; have := mul_nonneg (hA p l) (hA l p); omega
    have : (A ^ 2) p p = A p p * A p p := by
      rw [sq, Matrix.mul_apply]
      exact Finset.sum_eq_single p (fun l _ hl => hz l hl) (by simp)
    rcases hd p with h0 | h0 <;> rw [this, h0] at hp <;> norm_num at hp
  have hdp : A p p = 0 := by
    rcases hd p with h | h
    · exact h
    · have := hU p q h hqp; omega
  have hdq : A q q = 0 := by
    rcases hd q with h | h
    · exact h
    · have := hU q p h (Ne.symm hqp); rw [mul_comm] at this; omega
  have hpq1 : 1 ≤ A p q := by
    by_contra h; have : A p q = 0 := by have := hA p q; omega
    rw [this] at hpq; simp at hpq
  have hqp1 : 1 ≤ A q p := by
    by_contra h; have : A q p = 0 := by have := hA q p; omega
    rw [this] at hpq; simp at hpq
  have hEp : 1 ≤ (A ^ 4) p p - A p p := by
    have h2 := hb_a2 A hA p q (Ne.symm hqp)
    have h4 := hb_sq4 A hA p
    rw [hdp] at h2 ⊢
    nlinarith [hb_nn A hA 2 p p]
  -- a triangle
  have hG : ∑ i, ((A ^ 3) i i - A i i) = 3 := by rw [Finset.sum_sub_distrib]; linarith
  obtain ⟨i0, hi0⟩ : ∃ i, A i i + 1 ≤ (A ^ 3) i i := by
    by_contra h
    push_neg at h
    have : ∑ i, ((A ^ 3) i i - A i i) ≤ ∑ _i : Fin (k + 3), (0 : ℤ) :=
      Finset.sum_le_sum (fun i _ => by have := h i; omega)
    simp at this; linarith
  obtain ⟨j0, l0, hji, hli, hlj, h1, h2, h3⟩ := hb_tri A hA hd hU i0 hi0
  -- triangle vertices are unlooped
  have unl : ∀ a b c, a ≠ c → 1 ≤ A a b → 1 ≤ A b c → 1 ≤ A c a → A a a = 0 := by
    intro a b c hac hab hbc hca
    rcases hd a with h | h
    · exact h
    · exfalso
      have hap : a ≠ p := by intro e; rw [e, hdp] at h; norm_num at h
      exact hb_rot (k + 3) A hA a b c p hac hap hab hbc hca h hEp hE hEnn
  have u1 := unl i0 j0 l0 hli.symm h1 h2 h3
  have u2 := unl j0 l0 i0 hji h2 h3 h1
  have u3 := unl l0 i0 j0 hlj h3 h1 h2
  -- the unlooped vertices are exactly the triangle
  have hcard1 : (Finset.univ.filter (fun x => A x x = 1)).card = k := by
    have : ∑ x, A x x = ∑ x, (if A x x = 1 then (1 : ℤ) else 0) :=
      Finset.sum_congr rfl (fun x _ => by rcases hd x with h | h <;> simp [h])
    rw [this, Finset.sum_boole] at T1
    exact_mod_cast T1
  have hcard0 : (Finset.univ.filter (fun x => ¬ A x x = 1)).card = 3 := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun x => A x x = 1)
    rw [hcard1, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hS : ∀ w, A w w = 0 → w = i0 ∨ w = j0 ∨ w = l0 := by
    have hsub : ({i0, j0, l0} : Finset (Fin (k + 3))) ⊆
        Finset.univ.filter (fun x => ¬ A x x = 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl | rfl <;> simp [u1, u2, u3]
    have hc3 : ({i0, j0, l0} : Finset (Fin (k + 3))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hlj.symm]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hji.symm, hli.symm⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard0, hc3])
    intro w hw
    have : w ∈ Finset.univ.filter (fun x => ¬ A x x = 1) := by simp [hw]
    rw [← heq] at this
    simpa using this
  -- orientation
  have hpos : ∀ x y, 1 ≤ A x y * A y x → 1 ≤ A x y ∧ 1 ≤ A y x := by
    intro x y h
    constructor
    · by_contra h'; have : A x y = 0 := by have := hA x y; omega
      rw [this] at h; simp at h
    · by_contra h'; have : A y x = 0 := by have := hA y x; omega
      rw [this] at h; simp at h
  obtain ⟨x, y, z, hxy, hyz, hxz, exy, eyz, ezx, eyx, hxyz⟩ : ∃ x y z : Fin (k + 3),
      x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ 1 ≤ A x y ∧ 1 ≤ A y z ∧ 1 ≤ A z x ∧ 1 ≤ A y x ∧
      ∀ w, A w w = 0 → w = x ∨ w = y ∨ w = z := by
    have hp' := hS p hdp
    have hq' := hS q hdq
    obtain ⟨b1, b2⟩ := hpos p q hpq
    have m1 : ∀ w, A w w = 0 → w = l0 ∨ w = i0 ∨ w = j0 := fun w hw => by
      rcases hS w hw with h | h | h
      exacts [Or.inr (Or.inl h), Or.inr (Or.inr h), Or.inl h]
    have m2 : ∀ w, A w w = 0 → w = j0 ∨ w = l0 ∨ w = i0 := fun w hw => by
      rcases hS w hw with h | h | h
      exacts [Or.inr (Or.inr h), Or.inl h, Or.inr (Or.inl h)]
    rcases hp' with hp1 | hp1 | hp1 <;> rcases hq' with hq1 | hq1 | hq1 <;>
      rw [hp1, hq1] at b1 b2
    · exact absurd (hq1.trans hp1.symm) hqp
    · exact ⟨i0, j0, l0, hji.symm, hlj.symm, hli.symm, h1, h2, h3, b2, hS⟩
    · exact ⟨l0, i0, j0, hli, hji.symm, hlj, h3, h1, h2, b1, m1⟩
    · exact ⟨i0, j0, l0, hji.symm, hlj.symm, hli.symm, h1, h2, h3, b1, hS⟩
    · exact absurd (hq1.trans hp1.symm) hqp
    · exact ⟨j0, l0, i0, hlj.symm, hli, hji, h2, h3, h1, b2, m2⟩
    · exact ⟨l0, i0, j0, hli, hji.symm, hlj, h3, h1, h2, b2, m1⟩
    · exact ⟨j0, l0, i0, hlj.symm, hli, hji, h2, h3, h1, b1, m2⟩
    · exact absurd (hq1.trans hp1.symm) hqp
  -- embedding of the plastic graph
  set e : Fin 3 → Fin (k + 3) := ![x, y, z] with he
  have heinj : Function.Injective e := by
    intro u w h
    fin_cases u <;> fin_cases w <;> simp [he] at h ⊢
    all_goals first
      | exact absurd h hxy
      | exact absurd h hyz
      | exact absurd h hxz
      | exact absurd h.symm hxy
      | exact absurd h.symm hyz
      | exact absurd h.symm hxz
  have hB : ∀ u w, 0 ≤ hbB0 u w := by
    intro u w; fin_cases u <;> fin_cases w <;> simp [hbB0]
  have hBA : ∀ u w, hbB0 u w ≤ A (e u) (e w) := by
    intro u w
    fin_cases u <;> fin_cases w <;> simp [hbB0, he]
    all_goals first
      | assumption
      | exact hA _ _
  have hemb := hb_emb A hA hbB0 hB e heinj hBA
  -- a looped vertex and its out-neighbour
  have hSc : ((Finset.univ.image e)ᶜ).card = k := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ heinj, Finset.card_univ]
    simp
  obtain ⟨v, hv⟩ : ((Finset.univ.image e)ᶜ).Nonempty := by
    rw [← Finset.card_pos, hSc]; omega
  have hloop : ∀ w ∈ (Finset.univ.image e)ᶜ, A w w = 1 := by
    intro w hw
    rcases hd w with h | h
    · exfalso
      rw [Finset.mem_compl, Finset.mem_image] at hw
      apply hw
      rcases hxyz w h with rfl | rfl | rfl
      · exact ⟨0, Finset.mem_univ _, rfl⟩
      · exact ⟨1, Finset.mem_univ _, rfl⟩
      · exact ⟨2, Finset.mem_univ _, rfl⟩
    · exact h
  have hvx : x ≠ v := by
    intro h; rw [Finset.mem_compl, Finset.mem_image] at hv
    exact hv ⟨0, Finset.mem_univ _, by rw [← h]; rfl⟩
  obtain ⟨u, huv, hu⟩ : ∃ u, u ≠ v ∧ 1 ≤ A v u := by
    by_contra h
    push_neg at h
    have h0 : ∀ u, u ≠ v → A v u = 0 := fun u hu => by have := h u hu; have := hA v u; omega
    have := hb_row A v h0 M x hvx
    have := hM v x
    omega
  have hvv : 2 ≤ (A ^ (M + 1)) v v := by
    have t1 := hb_t2' A hA M v v v u (Ne.symm huv)
    have t2 := hM v v
    have t3 := hM u v
    rw [hloop v hv] at t1
    nlinarith
  -- count
  have hsplit := Finset.sum_add_sum_compl (Finset.univ.image e) (fun w => (A ^ (M + 1)) w w)
  rw [tr (M + 1), Finset.sum_image (fun a _ b _ h => heinj h)] at hsplit
  have hin : hbS (M + 1) ≤ ∑ u, (A ^ (M + 1)) (e u) (e u) := by
    rw [← (hbB0_trace (M + 1)).1]
    exact Finset.sum_le_sum (fun u _ => hemb (M + 1) u u)
  have hout : (k : ℤ) + 1 ≤ ∑ w ∈ (Finset.univ.image e)ᶜ, (A ^ (M + 1)) w w := by
    rw [← Finset.add_sum_erase _ _ hv]
    have : ∑ w ∈ ((Finset.univ.image e)ᶜ).erase v, (1 : ℤ) ≤
        ∑ w ∈ ((Finset.univ.image e)ᶜ).erase v, (A ^ (M + 1)) w w := by
      refine Finset.sum_le_sum (fun w hw => ?_)
      have := hb_diag A hA (M + 1) w
      rw [hloop w (Finset.mem_of_mem_erase hw), one_pow] at this
      exact this
    rw [Finset.sum_const, Finset.card_erase_of_mem hv, hSc] at this
    simp at this
    have hk1 : ((k - 1 : ℕ) : ℤ) = k - 1 := by omega
    rw [hk1] at this
    linarith
  linarith

def hbA0 : Matrix (Fin (0 + 3)) (Fin (0 + 3)) ℤ := !![0, 0, 1; 1, 0, 0; 1, 1, 0]

theorem hb_real0 : Realizes 0 := by
  refine ⟨hbA0, ?_, ⟨5, ?_⟩, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hbA0]
  · have h5 : hbA0 ^ 5 = !![2, 1, 1; 1, 1, 1; 2, 1, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [h5]; intro i j; fin_cases i <;> fin_cases j <;> simp
  · rw [pow_zero, mul_one, Matrix.charpoly, Matrix.det_fin_three]
    simp [hbA0, Matrix.charmatrix_apply, Matrix.diagonal_apply]
    ring

theorem hb_quad : QuadraticClassification := by
  intro T D
  constructor
  · rintro ⟨A, hA, ⟨m, hm⟩, hc⟩
    rw [Matrix.charpoly_fin_two] at hc
    have h0 := congrArg (fun p => Polynomial.coeff p 0) hc
    have h1 := congrArg (fun p => Polynomial.coeff p 1) hc
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h0 h1
    norm_num at h0 h1
    rw [Matrix.trace_fin_two] at h1
    rw [Matrix.det_fin_two] at h0
    have ha := hA 0 0
    have hb := hA 0 1
    have hc' := hA 1 0
    have hd := hA 1 1
    have hb1 : 1 ≤ A 0 1 := by
      by_contra hne
      have hz : A 0 1 = 0 := by omega
      have h01 : ∀ m, (A ^ m) 0 1 = 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih, hz]; ring
      exact absurd (h01 m) (ne_of_gt (hm 0 1))
    have hc1 : 1 ≤ A 1 0 := by
      by_contra hne
      have hz : A 1 0 = 0 := by omega
      have h10 : ∀ m, (A ^ m) 1 0 = 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih, hz]; ring
      exact absurd (h10 m) (ne_of_gt (hm 1 0))
    have hT : 1 ≤ T := by
      by_contra hne
      have ha0 : A 0 0 = 0 := by omega
      have hd0 : A 1 1 = 0 := by omega
      have : ∀ m, (A ^ m) 0 0 * (A ^ m) 0 1 = 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
            ha0, hd0]
          linear_combination (A 1 0 * A 0 1) * ih
      have := this m
      have := hm 0 0
      have := hm 0 1
      nlinarith
    refine ⟨hT, ?_⟩
    have hT2 : T = 2 * (T / 2) + T % 2 := by omega
    have hr : T % 2 = 0 ∨ T % 2 = 1 := by omega
    set h := T / 2
    have hdd : A 1 1 = T - A 0 0 := by linarith
    rw [hdd] at h0
    rcases hr with hr | hr
    · rw [hr] at hT2
      nlinarith [sq_nonneg (A 0 0 - h)]
    · rw [hr] at hT2
      rcases le_or_gt (A 0 0) h with hl | hl
      · nlinarith
      · nlinarith
  · rintro ⟨hT, hD⟩
    have hh : 0 ≤ T / 2 := by omega
    have hh2 : 1 ≤ T - T / 2 := by omega
    refine ⟨!![T / 2, 1; T / 2 * (T - T / 2) - D, T - T / 2], ?_, ⟨2, ?_⟩, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp <;> omega
    · intro i j
      rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp <;> nlinarith
    · rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
      simp

theorem OMA.solution : type_of% @OMA.S_mo_196691.main := by
  refine ⟨fun k => ⟨fun h => ?_, fun h => ?_⟩, hb_quad⟩
  · by_contra hk
    exact hb_noreal k (by omega) h
  · subst h; exact hb_real0
