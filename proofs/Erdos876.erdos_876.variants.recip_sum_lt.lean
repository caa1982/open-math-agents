import FormalConjectures.ErdosProblems.«876»

open Finset

namespace OMA.E876
open Erdos876 Classical

private noncomputable def F (A : Set ℕ) (x : ℕ) : Finset ℕ := (Icc 1 x).filter (· ∈ A)
private lemma mem_F {A : Set ℕ} {x a : ℕ} : a ∈ F A x ↔ 1 ≤ a ∧ a ≤ x ∧ a ∈ A := by simp [F, and_assoc]
private lemma F_mono (A : Set ℕ) {x y : ℕ} (h : x ≤ y) : F A x ⊆ F A y := fun _ ha => by rw [mem_F] at ha ⊢; exact ⟨ha.1, by omega, ha.2.2⟩

private lemma key (A : Set ℕ) (hs : IsSubsetSumFree A) (y x : ℕ) :
    ((F A y).card + 1) * (F A x).card ≤ x + ((F A y).card + 1) * ((∑ a ∈ F A y, a) + (F A y).card) := by
  set k := (F A y).card; set S := ∑ a ∈ F A y, a; let I := insert 0 (F A y)
  have hI : I.card = k + 1 := by simp [I, card_insert_of_notMem (by simp [mem_F] : (0 : ℕ) ∉ F A y), k]
  let G : ℕ → Finset ℕ := fun c => ((F A x).filter fun a => c < a ∧ a + ∑ b ∈ F A c, b ≤ x).image (· + ∑ b ∈ F A c, b)
  have hdisj : (I : Set ℕ).PairwiseDisjoint G := by
    have main : ∀ c ∈ I, ∀ c' ∈ I, c < c' → Disjoint (G c) (G c') := fun c _ c' hc' hlt => disjoint_left.2 fun z hz hz' => by
      simp only [G, mem_image, mem_filter] at hz hz'
      obtain ⟨a, ⟨haF, hca, _⟩, rfl⟩ := hz; obtain ⟨b, ⟨hbF, hcb, _⟩, hab⟩ := hz'
      have hc'F : c' ∈ F A y := (mem_insert.1 hc').resolve_left (by omega)
      have hc'm : c' ∈ F A c' \ F A c := by rw [mem_F] at hc'F; exact mem_sdiff.2 ⟨mem_F.2 ⟨hc'F.1, le_rfl, hc'F.2.2⟩, fun h => by rw [mem_F] at h; omega⟩
      have hsd : ∑ i ∈ F A c' \ F A c, i + ∑ i ∈ F A c, i = ∑ i ∈ F A c', i := sum_sdiff (F_mono A hlt.le)
      have hpos : 0 < ∑ i ∈ F A c' \ F A c, i := sum_pos' (fun _ _ => Nat.zero_le _) ⟨c', hc'm, by omega⟩
      rw [mem_F] at haF hbF
      refine (hs a haF.2.2).2 ⟨insert b (F A c' \ F A c), ?_, ?_⟩
      · intro w hw; simp only [coe_insert, Set.mem_insert_iff, mem_coe, mem_sdiff, mem_F] at hw
        exact ⟨hw.elim (fun h => h ▸ hbF.2.2) (·.1.2.2), show w < a by rcases hw with rfl | hw <;> omega⟩
      · rw [sum_insert (fun h => by rw [mem_sdiff, mem_F] at h; omega)]; omega
    intro c hc c' hc' hne; rcases lt_or_gt_of_ne hne with h | h; exact main c hc c' hc' h; exact (main c' hc' c hc h).symm
  have hGcard : ∀ c ∈ I, (F A x).card ≤ (G c).card + S + k := fun c hc => by
    have hsub := F_mono A (show c ≤ y from (mem_insert.1 hc).elim (by omega) fun h => (mem_F.1 h).2.1)
    have hSc : ∑ b ∈ F A c, b ≤ S := sum_le_sum_of_subset hsub
    have hkc : (F A c).card ≤ k := card_le_card hsub
    set Sc := ∑ b ∈ F A c, b
    have hinj : (G c).card = ((F A x).filter fun a => c < a ∧ a + Sc ≤ x).card := card_image_of_injective _ (add_left_injective Sc)
    have hcov : F A x ⊆ ((F A x).filter fun a => c < a ∧ a + Sc ≤ x) ∪ (F A c ∪ Ioc (x - Sc) x) := fun a ha => by
      rw [mem_F] at ha; by_cases h1 : c < a ∧ a + Sc ≤ x
      · exact mem_union_left _ (mem_filter.2 ⟨mem_F.2 ha, h1⟩)
      · exact mem_union_right _ ((not_and_or.1 h1).elim (fun _ => mem_union_left _ (mem_F.2 ⟨ha.1, by omega, ha.2.2⟩))
          fun _ => mem_union_right _ (mem_Ioc.2 (by omega)))
    have := card_le_card hcov; have := card_union_le ((F A x).filter fun a => c < a ∧ a + Sc ≤ x) (F A c ∪ Ioc (x - Sc) x)
    have h3 := card_union_le (F A c) (Ioc (x - Sc) x); simp only [Nat.card_Ioc] at h3; omega
  have hsum : ∑ c ∈ I, (G c).card ≤ x := by
    rw [← card_biUnion hdisj]
    have hGsub : I.biUnion G ⊆ Icc 1 x := biUnion_subset.2 fun c _ z hz => by
      simp only [G, mem_image, mem_filter, mem_F] at hz; obtain ⟨a, ⟨⟨_, _, _⟩, _, _⟩, rfl⟩ := hz; exact mem_Icc.2 (by omega)
    exact (card_le_card hGsub).trans_eq (by simp)
  have hle := sum_le_sum hGcard; simp only [sum_const, smul_eq_mul, hI, sum_add_distrib] at hle; nlinarith

private lemma ivt (A : Set ℕ) (z m : ℕ) (hm : m ≤ (F A z).card) : ∃ y ≤ z, (F A y).card = m := by
  induction z with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    have : F A 0 = ∅ := by ext a; simp [mem_F]; omega
    rw [this] at hm ⊢; simp at hm ⊢; omega
  | succ z ih =>
    rcases Nat.lt_or_ge (F A z).card m with h | h
    · have hsub : F A (z + 1) ⊆ insert (z + 1) (F A z) := fun a ha => by
        rw [mem_F] at ha; rcases Nat.lt_or_ge a (z + 1) with _ | _
        · exact mem_insert_of_mem (mem_F.2 ⟨ha.1, by omega, ha.2.2⟩)
        · rw [show a = z + 1 by omega]; exact mem_insert_self _ _
      have := (card_le_card hsub).trans (card_insert_le _ _); exact ⟨z + 1, le_rfl, by omega⟩
    · obtain ⟨y, hy, hy'⟩ := ih h; exact ⟨y, by omega, hy'⟩

private lemma num1 (t : ℕ) (ht : 30 ≤ t) : 32 * (t + 2) ^ 4 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]; set u := n + 2; have hu : 32 ≤ u := by omega
    have : (u + 1) ^ 4 ≤ 2 * u ^ 4 := by
      nlinarith [pow_le_pow_left₀ (Nat.zero_le _) hu 2, pow_le_pow_left₀ (Nat.zero_le _) hu 3, Nat.mul_le_mul_right (u ^ 3) hu]
    rw [show n + 1 + 2 = u + 1 by omega]; nlinarith

private noncomputable def β (A : Set ℕ) (j : ℕ) : ℝ := ∑ a ∈ F A (2 ^ (j + 1)) \ F A (2 ^ j), (1 : ℝ) / a
private noncomputable def D (A : Set ℕ) (j : ℕ) : ℕ := (F A (2 ^ (j + 1)) \ F A (2 ^ j)).card

private lemma β_le (A : Set ℕ) (j : ℕ) : β A j ≤ (D A j : ℝ) / 2 ^ j := by
  unfold β D; rw [div_eq_mul_one_div]
  simpa [nsmul_eq_mul] using sum_le_card_nsmul (F A (2 ^ (j + 1)) \ F A (2 ^ j)) (fun a : ℕ => (1 : ℝ) / a) ((1 : ℝ) / 2 ^ j) fun a ha => by
    rw [mem_sdiff, mem_F, mem_F] at ha
    have : 2 ^ j < a := by by_contra hc; exact ha.2 ⟨ha.1.1, by omega, ha.1.2.2⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast this.le)

private lemma D_le (A : Set ℕ) (j : ℕ) : D A j ≤ 2 ^ j := by
  have h := card_le_card (show F A (2 ^ (j + 1)) \ F A (2 ^ j) ⊆ Ioc (2 ^ j) (2 ^ (j + 1)) from fun a ha => by
    rw [mem_sdiff, mem_F, mem_F] at ha; rw [mem_Ioc]; by_contra hc; exact ha.2 ⟨ha.1.1, by omega, ha.1.2.2⟩)
  rw [Nat.card_Ioc] at h; have := pow_succ 2 j; unfold D; omega

private noncomputable def C (A : Set ℕ) (J : ℕ) : Finset ℕ := (Icc 1 J).filter fun j => 2 ^ j < j ^ 2 * D A j
private noncomputable def rk (A : Set ℕ) (J j : ℕ) : ℕ := ((C A J).filter (· ≤ j)).card

private lemma rk_le (A : Set ℕ) (J c : ℕ) : rk A J c ≤ c := by
  unfold rk; simpa using card_le_card (show (C A J).filter (· ≤ c) ⊆ Icc 1 c from fun a ha => by simp only [C, mem_filter, mem_Icc] at ha; rw [mem_Icc]; omega)

private lemma rk_pos (A : Set ℕ) (J c : ℕ) (hc : c ∈ C A J) : 1 ≤ rk A J c := card_pos.2 ⟨c, mem_filter.2 ⟨hc, le_rfl⟩⟩

private lemma rk_lt (A : Set ℕ) (J c c' : ℕ) (hc' : c' ∈ C A J) (h : c < c') : rk A J c < rk A J c' :=
  card_lt_card ⟨fun a ha => by simp only [mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩,
    fun hsub => by have := hsub (mem_filter.2 ⟨hc', le_rfl⟩); simp only [mem_filter] at this; omega⟩

private lemma rk_injOn (A : Set ℕ) (J : ℕ) : Set.InjOn (rk A J) (C A J) := fun c hc c' hc' h => by
  by_contra hne; rcases lt_or_gt_of_ne hne with h' | h'
  · exact absurd h (rk_lt A J c c' hc' h').ne
  · exact absurd h (rk_lt A J c' c hc h').ne'

private lemma second_class (A : Set ℕ) (hs : IsSubsetSumFree A) (J j : ℕ) (hj : j ∈ C A J) (hr : 100 ≤ rk A J j) :
    β A j ≤ 4 / ((rk A J j : ℝ) ^ 2) := by
  set r := rk A J j; set m := (r + 1) / 2
  obtain ⟨t, htC, htj, htm⟩ : ∃ t ∈ C A J, t ≤ j ∧ rk A J t = m := by
    set Cj := (C A J).filter (· ≤ j)
    have hsub : Cj.image (rk A J) ⊆ Icc 1 r := fun i hi => by
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hi; rw [mem_filter] at hc; rw [mem_Icc]
      refine ⟨rk_pos A J c hc.1, ?_⟩; rcases Nat.lt_or_ge c j with h | h; exact (rk_lt A J c j hj h).le; rw [show c = j by omega]
    have hcard : (Icc 1 r).card ≤ (Cj.image (rk A J)).card := by
      rw [card_image_of_injOn ((rk_injOn A J).mono fun _ hx => (mem_filter.1 hx).1)]; simp [Cj, r, rk]
    have hm : m ∈ Cj.image (rk A J) := by rw [eq_of_subset_of_card_le hsub hcard, mem_Icc]; omega
    obtain ⟨t, ht, htm⟩ := mem_image.1 hm; rw [mem_filter] at ht; exact ⟨t, ht.1, ht.2, htm⟩
  have hmt : m ≤ t := htm ▸ rk_le A J t
  have hgap : r - m ≤ j - t := by
    rw [← htm]; unfold r rk
    have hsub : (C A J).filter (· ≤ t) ⊆ (C A J).filter (· ≤ j) := fun _ ha => by simp only [mem_filter] at ha ⊢; exact ⟨ha.1, by omega⟩
    have h := card_le_card (show (C A J).filter (· ≤ j) \ (C A J).filter (· ≤ t) ⊆ Ioc t j from fun _ ha => by
      simp only [mem_sdiff, mem_filter, not_and, not_le] at ha; exact mem_Ioc.2 ⟨ha.2 ha.1.1, ha.1.2⟩)
    rwa [card_sdiff_of_subset hsub, Nat.card_Ioc] at h
  set q := r - m
  have htC' : 2 ^ t < t ^ 2 * D A t := (mem_filter.1 htC).2
  have hn1 := num1 t (by omega)
  have hDt : r ^ 2 ≤ D A t := by
    by_contra! hcon
    have e1 := Nat.mul_le_mul_left (t ^ 2) hcon.le
    have e2 := Nat.mul_le_mul_left (t ^ 2) (Nat.pow_le_pow_left (by omega : r ≤ 2 * t) 2)
    have : t ^ 2 * (2 * t) ^ 2 = 4 * t ^ 4 := by ring
    have := Nat.pow_le_pow_left (by omega : t ≤ t + 2) 4; omega
  have hpow : 2 * (r ^ 2 + 1) ^ 2 ≤ 2 ^ (j - t) := by
    have hq1 := num1 q (by omega)
    have hrq : r ≤ 2 * q + 1 := by omega
    have a2 := Nat.pow_le_pow_left (show r ^ 2 + 1 ≤ 4 * (q + 2) ^ 2 by nlinarith) 2
    have a3 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hgap
    have a4 : (4 * (q + 2) ^ 2) ^ 2 = 16 * (q + 2) ^ 4 := by ring
    omega
  obtain ⟨y, hy, hyK⟩ := ivt A _ (r ^ 2) (hDt.trans (card_le_card sdiff_subset))
  have hk := key A hs y (2 ^ (j + 1)); rw [hyK] at hk
  have hS : ∑ a ∈ F A y, a ≤ r ^ 2 * 2 ^ (t + 1) :=
    (sum_le_card_nsmul _ _ _ fun _ ha => (mem_F.1 ha).2.1).trans (by rw [hyK, smul_eq_mul]; exact Nat.mul_le_mul_left _ hy)
  have h2 : (r ^ 2 + 1) * (∑ a ∈ F A y, a + r ^ 2) ≤ 2 ^ (j + 1) := by
    have h1 : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
    calc (r ^ 2 + 1) * (∑ a ∈ F A y, a + r ^ 2) ≤ (r ^ 2 + 1) * (r ^ 2 * 2 ^ (t + 1) + r ^ 2 * 2 ^ (t + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = 2 * (r ^ 2 + 1) * r ^ 2 * 2 ^ (t + 1) := by ring
      _ ≤ 2 * (r ^ 2 + 1) ^ 2 * 2 ^ (t + 1) := Nat.mul_le_mul_right _ (by nlinarith)
      _ ≤ 2 ^ (j - t) * 2 ^ (t + 1) := Nat.mul_le_mul_right _ hpow
      _ = 2 ^ (j + 1) := by rw [← pow_add]; congr 1; omega
  have hc : (r ^ 2 + 1) * (F A (2 ^ (j + 1))).card ≤ 2 ^ (j + 2) := by rw [pow_succ 2 (j + 1)]; omega
  refine (β_le A j).trans ?_
  have hDj : (D A j : ℝ) ≤ (F A (2 ^ (j + 1))).card := by exact_mod_cast card_le_card (sdiff_subset (s := F A (2 ^ (j + 1))))
  have hc' : ((r : ℝ) ^ 2 + 1) * ((F A (2 ^ (j + 1))).card : ℝ) ≤ 4 * (2 : ℝ) ^ j := by
    rw [show (4 : ℝ) * (2 : ℝ) ^ j = (2 : ℝ) ^ (j + 2) by ring]; exact_mod_cast hc
  have hr0 : (0 : ℝ) < (r : ℝ) ^ 2 := by
    have : (100 : ℝ) ≤ r := by exact_mod_cast hr
    positivity
  rw [div_le_div_iff₀ (by positivity) hr0]
  nlinarith [mul_le_mul_of_nonneg_right hDj hr0.le, Nat.cast_nonneg (α := ℝ) (F A (2 ^ (j + 1))).card]

private lemma finset_bound (A : Set ℕ) (hs : IsSubsetSumFree A) (u : Finset A) :
    ∑ a ∈ u, (1 : ℝ) / ((a : ℕ) : ℝ) ≤ 3 / 2 + 2 + (99 + 8 / 100) := by
  set J := ∑ a ∈ u, (a : ℕ)
  have hsub : u.map (Function.Embedding.subtype _) ⊆ F A (2 ^ (J + 1)) := fun x hx => by
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    have h1 : (a : ℕ) ≤ J := single_le_sum (f := fun a : A => (a : ℕ)) (fun _ _ => Nat.zero_le _) ha
    have h2 : J < 2 ^ J := Nat.lt_two_pow_self
    have h3 : 2 ^ J ≤ 2 ^ (J + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact mem_F.2 ⟨(hs a a.2).1, by simp; omega, a.2⟩
  refine ((show ∑ a ∈ u, (1 : ℝ) / ((a : ℕ) : ℝ) = ∑ x ∈ u.map (Function.Embedding.subtype _), (1 : ℝ) / x by rw [sum_map]; rfl) ▸
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  have htot : ∑ a ∈ F A (2 ^ (J + 1)), (1 : ℝ) / a = ∑ a ∈ F A 2, (1 : ℝ) / a + ∑ j ∈ Icc 1 J, β A j := by
    induction J with
    | zero => simp
    | succ J ih =>
      have hsub' : F A (2 ^ (J + 1)) ⊆ F A (2 ^ (J + 1 + 1)) := F_mono A (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [sum_Icc_succ_top (by omega), ← add_assoc, ← ih, β, ← sum_sdiff hsub']; ring
  have hC : C A J ⊆ Icc 1 J := filter_subset _ _
  rw [htot, ← sum_sdiff hC]
  have hsm : ∑ a ∈ F A 2, (1 : ℝ) / a ≤ 3 / 2 :=
    (sum_le_sum_of_subset_of_nonneg (fun a ha => by rw [mem_F] at ha; simp; omega : F A 2 ⊆ {1, 2}) fun _ _ _ => by positivity).trans_eq (by norm_num)
  have h1st : ∑ j ∈ Icc 1 J \ C A J, β A j ≤ 2 := calc
    _ ≤ ∑ j ∈ Icc 1 J \ C A J, (((j : ℕ) : ℝ) ^ 2)⁻¹ := sum_le_sum fun j hj => by
          obtain ⟨hI, hC⟩ := mem_sdiff.1 hj
          have h1 : 1 ≤ j := (mem_Icc.1 hI).1
          have hle : j ^ 2 * D A j ≤ 2 ^ j := by simp only [C, mem_filter, not_and, not_lt] at hC; exact hC hI
          refine (β_le A j).trans ?_; rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
          have : ((j ^ 2 * D A j : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast hle
          push_cast at this; linarith
    _ ≤ ∑ j ∈ Ioo 0 (J + 1), (((j : ℕ) : ℝ) ^ 2)⁻¹ := sum_le_sum_of_subset_of_nonneg (fun j hj => by rw [mem_sdiff, mem_Icc] at hj; rw [mem_Ioo]; omega) fun _ _ _ => by positivity
    _ ≤ 2 / ((0 : ℕ) + 1) := sum_Ioo_inv_sq_le 0 (J + 1)
    _ = 2 := by norm_num
  have h2nd : ∑ j ∈ C A J, β A j ≤ 99 + 8 / 100 := by
    rw [← sum_filter_add_sum_filter_not (C A J) (fun j => rk A J j < 100)]
    have hinj := rk_injOn A J
    have p1 : ∑ j ∈ (C A J).filter (fun j => rk A J j < 100), β A j ≤ 99 := calc
      _ ≤ ∑ _ ∈ (C A J).filter (fun j => rk A J j < 100), (1 : ℝ) := sum_le_sum fun j _ => (β_le A j).trans ((div_le_one (by positivity)).2 (by exact_mod_cast D_le A j))
      _ = ((C A J).filter (fun j => rk A J j < 100)).card := by simp
      _ ≤ 99 := by
        have this : ((C A J).filter (fun j => rk A J j < 100)).card ≤ (Icc 1 99).card :=
          card_le_card_of_injOn (rk A J) (fun c hc => by
            simp only [coe_filter, Set.mem_ofPred_eq] at hc; simp only [coe_Icc, Set.mem_Icc]; exact ⟨rk_pos A J c hc.1, by omega⟩)
            (hinj.mono fun _ hx => by simp only [coe_filter, Set.mem_ofPred_eq] at hx; exact hx.1)
        simp at this; exact_mod_cast this
    set C' := (C A J).filter (fun j => ¬ rk A J j < 100)
    have hinj' : Set.InjOn (rk A J) C' := hinj.mono fun _ hx => by simp only [C', coe_filter, Set.mem_ofPred_eq] at hx; exact hx.1
    have p2 : ∑ j ∈ C', β A j ≤ 8 / 100 := calc
      _ ≤ ∑ j ∈ C', 4 * (((rk A J j : ℕ) : ℝ) ^ 2)⁻¹ := sum_le_sum fun j hj => by
            simp only [C', mem_filter, not_lt] at hj; rw [← div_eq_mul_inv]; exact second_class A hs J j hj.1 hj.2
      _ = ∑ i ∈ C'.image (rk A J), 4 * (((i : ℕ) : ℝ) ^ 2)⁻¹ := by rw [sum_image hinj']
      _ ≤ ∑ i ∈ Ioo 99 (J + 1), 4 * (((i : ℕ) : ℝ) ^ 2)⁻¹ := sum_le_sum_of_subset_of_nonneg (fun i hi => by
            obtain ⟨c, hc, rfl⟩ := mem_image.1 hi; have ⟨hc1, hc2⟩ := mem_filter.1 hc
            have := mem_Icc.1 (mem_filter.1 hc1).1; have := rk_le A J c; rw [mem_Ioo]; omega) fun _ _ _ => by positivity
      _ = 4 * ∑ i ∈ Ioo 99 (J + 1), (((i : ℕ) : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
      _ ≤ 4 * (2 / ((99 : ℕ) + 1)) := mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le 99 (J + 1)) (by norm_num)
      _ = 8 / 100 := by norm_num
    linarith
  linarith

end OMA.E876

open OMA.E876 in
theorem OMA.solution : type_of% @Erdos876.erdos_876.variants.recip_sum_lt := fun A _ hs =>
  ⟨∑' a : A, (1 : ℝ) / (a : ℕ), by
    have : ∑' a : A, (1 : ℝ) / (a : ℕ) ≤ 3 / 2 + 2 + (99 + 8 / 100) := tsum_le_of_sum_le' (by norm_num) (finset_bound A hs)
    linarith, (summable_of_sum_le (fun _ => by positivity) (finset_bound A hs)).hasSum⟩
