import FormalConjectures.ErdosProblems.«1036»

namespace OMA.E1036
open SimpleGraph Finset Filter
open scoped Classical

private lemma bic_of_sets {n : ℕ} (H : SimpleGraph (Fin n)) (k : ℕ) (E D : Finset (Fin n))
    (hd : Disjoint E D) (hE : k ≤ E.card) (hD : k ≤ D.card) (ha : ∀ u ∈ E, ∀ v ∈ D, H.Adj u v) :
    (completeBipartiteGraph (Fin k) (Fin k)).IsContained H := by
  obtain ⟨E', hE'E, hE'c⟩ := exists_subset_card_eq hE
  obtain ⟨D', hD'D, hD'c⟩ := exists_subset_card_eq hD
  let e := E'.orderEmbOfFin hE'c; let d := D'.orderEmbOfFin hD'c
  have he (i) : e i ∈ E := hE'E (E'.orderEmbOfFin_mem hE'c i)
  have hdm (i) : d i ∈ D := hD'D (D'.orderEmbOfFin_mem hD'c i)
  refine ⟨⟨⟨Sum.elim e d, ?_⟩, ?_⟩⟩
  · rintro (i | i) (j | j) h <;> simp at h
    · exact ha _ (he i) _ (hdm j)
    · exact (ha _ (he j) _ (hdm i)).symm
  · rintro (i | i) (j | j) h <;> dsimp at h
    · rw [e.injective h]
    · exact absurd (h ▸ hdm j) (Finset.disjoint_left.1 hd (he i))
    · exact absurd (h.symm ▸ hdm i) (Finset.disjoint_left.1 hd (he j))
    · rw [d.injective h]

private def isoSetoid {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Setoid (Finset (Fin n)) where
  r Y Y' := Nonempty (G.induce (↑(A ∪ Y) : Set (Fin n)) ≃g G.induce (↑(A ∪ Y') : Set (Fin n)))
  iseqv := ⟨fun _ => ⟨Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

private lemma sub_of_fix {n : ℕ} (G : SimpleGraph (Fin n)) {A C Y Y' : Finset (Fin n)} (hAC : Disjoint A C)
    (htr : ∀ y ∈ C, ∀ z ∈ C, (∀ a ∈ A, G.Adj y a ↔ G.Adj z a) → y = z) (hY : Y ⊆ C) (hY' : Y' ⊆ C)
    (σ : G.induce (↑(A ∪ Y) : Set (Fin n)) ≃g G.induce (↑(A ∪ Y') : Set (Fin n)))
    (hσ : ∀ a (ha : a ∈ A), (σ ⟨a, by simp [ha]⟩ : Fin n) = a) : Y ⊆ Y' := by
  intro y hy
  have hyA : y ∉ A := fun h => Finset.disjoint_left.1 hAC h (hY hy)
  have hyU : y ∈ (↑(A ∪ Y) : Set (Fin n)) := by simp [hy]
  set z := σ ⟨y, hyU⟩ with hz
  rcases by simpa using z.2 with hzA | hzY'
  · have : (⟨z.1, by simp [hzA]⟩ : (↑(A ∪ Y) : Set (Fin n))) = ⟨y, hyU⟩ := σ.injective (Subtype.ext (hσ z.1 hzA))
    exact (hyA (by have h := congrArg Subtype.val this; simp at h; rw [← h]; exact hzA)).elim
  · rw [htr y (hY hy) z.1 (hY' hzY') fun a ha => by
      have h1 := σ.map_adj_iff (v := ⟨y, hyU⟩) (w := ⟨a, by simp [ha]⟩)
      rw [induce_adj, induce_adj, ← hz, hσ a ha] at h1; exact h1.symm]
    exact hzY'

private lemma rigid {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n) (A C : Finset (Fin n)) (hAC : Disjoint A C)
    (htr : ∀ y ∈ C, ∀ z ∈ C, (∀ a ∈ A, G.Adj y a ↔ G.Adj z a) → y = z) :
    Erdos1036.HasManyNonIsomorphicInducedSubgraphs G ((2 : ℝ) ^ C.card / (n : ℝ) ^ A.card) := by
  let S := isoSetoid G A
  let Q := C.powerset.image (Quotient.mk S)
  have hfib (q : Quotient S) : (C.powerset.filter fun Y => Quotient.mk S Y = q).card ≤ n ^ A.card := by
    set F := C.powerset.filter fun Y => Quotient.mk S Y = q
    rcases F.eq_empty_or_nonempty with hF | ⟨Ys, hYs⟩
    · simp [hF]
    have hrel {Y} (hY : Y ∈ F) : S.r Y Ys := Quotient.exact ((mem_filter.1 hY).2.trans (mem_filter.1 hYs).2.symm)
    let φ (Y : Finset (Fin n)) : {x // x ∈ A} → Fin n :=
      if h : S.r Y Ys then fun a => (Classical.choice h ⟨a.1, by simp [a.2]⟩).1 else fun a => a.1
    have hinj : Set.InjOn φ ↑F := fun Y hY Y' hY' hφ => by
      have hr := hrel hY; have hr' := hrel hY'
      simp only [φ, dif_pos hr, dif_pos hr'] at hφ
      let π := Classical.choice hr; let π' := Classical.choice hr'
      have hfix : ∀ a (ha : a ∈ A), ((π.trans π'.symm) ⟨a, by simp [ha]⟩ : Fin n) = a := fun a ha => by
        have h2 : π ⟨a, by simp [ha]⟩ = π' ⟨a, by simp [ha]⟩ := Subtype.ext (congrFun hφ ⟨a, ha⟩)
        show (π'.symm (π ⟨a, _⟩)).1 = a; rw [h2, RelIso.symm_apply_apply]
      have hY1 := mem_powerset.1 (mem_filter.1 hY).1; have hY2 := mem_powerset.1 (mem_filter.1 hY').1
      refine le_antisymm (sub_of_fix G hAC htr hY1 hY2 (π.trans π'.symm) hfix)
        (sub_of_fix G hAC htr hY2 hY1 (π.trans π'.symm).symm fun a ha => ?_)
      have h1 : (π.trans π'.symm) ⟨a, by simp [ha]⟩ = ⟨a, by simp [ha]⟩ := Subtype.ext (hfix a ha)
      rw [← h1, RelIso.symm_apply_apply]
    exact (card_le_card_of_injOn φ (fun _ _ => mem_coe.2 (mem_univ _)) hinj).trans (by simp)
  have hcount : 2 ^ C.card ≤ Q.card * n ^ A.card := by
    rw [← card_powerset, card_eq_sum_card_fiberwise (f := Quotient.mk S) (t := Q) (fun _ h => mem_coe.2 (mem_image_of_mem _ h))]
    exact (sum_le_sum fun q _ => hfib q).trans (by simp)
  let g (q : Quotient S) : Set (Fin n) := ↑(A ∪ q.out)
  have hginj : Function.Injective g := fun q q' h => by
    rw [← Quotient.out_eq q, ← Quotient.out_eq q']
    exact Quotient.sound (show Nonempty (G.induce (g q) ≃g G.induce (g q')) by rw [h]; exact ⟨Iso.refl⟩)
  refine ⟨g '' ↑Q, ?_, ?_⟩
  · rintro _ ⟨q, -, rfl⟩ _ ⟨q', -, rfl⟩ hne
    refine ⟨fun e => hne ?_⟩
    have : q = q' := by rw [← Quotient.out_eq q, ← Quotient.out_eq q']; exact Quotient.sound ⟨e⟩
    rw [this]
  · rw [Set.ncard_image_of_injective _ hginj, Set.ncard_coe_finset, div_le_iff₀ (by positivity)]
    exact_mod_cast hcount

private noncomputable def tr {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  A.filter (G.Adj v)

private lemma few_classes {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) {k₀ l q r₀ : ℕ} (hl : 1 ≤ l)
    (hT : (B.image (tr G A)).card < r₀) (h1 : 2 * k₀ ≤ l * q) (h2 : r₀ * q + l * (2 * k₀) ≤ B.card) :
    ∃ Λ ⊆ B.image (tr G A), Λ.card ≤ l ∧ 2 * k₀ ≤ (B.filter fun v => tr G A v ∈ Λ).card := by
  let T := B.image (tr G A)
  let cls (τ : Finset (Fin n)) := B.filter fun v => tr G A v = τ
  have hsum (Λ : Finset (Finset (Fin n))) : (B.filter fun v => tr G A v ∈ Λ).card = ∑ τ ∈ Λ, (cls τ).card := by
    rw [card_eq_sum_card_fiberwise (f := tr G A) (t := Λ) fun v hv => by simp only [coe_filter, Set.mem_setOf_eq] at hv; exact hv.2]
    refine sum_congr rfl fun τ hτ => congrArg card <| by ext v; simp only [mem_filter, cls]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hτ⟩, h.2⟩⟩
  let Λ0 := T.filter fun τ => q ≤ (cls τ).card
  have hBsplit : B.card = ∑ τ ∈ T, (cls τ).card := by
    rw [← hsum T]; congr 1; ext v; simp only [mem_filter, T, mem_image]; exact ⟨fun h => ⟨h, v, h, rfl⟩, And.left⟩
  have hsmall : ∑ τ ∈ T.filter (fun τ => ¬ q ≤ (cls τ).card), (cls τ).card ≤ r₀ * q :=
    (sum_le_sum (f := fun τ => (cls τ).card) (g := fun _ => q) fun τ hτ => by have := (mem_filter.1 hτ).2; omega).trans
      (by simpa using Nat.mul_le_mul_right q ((card_filter_le _ _).trans hT.le))
  have hlarge : B.card - r₀ * q ≤ ∑ τ ∈ Λ0, (cls τ).card := by
    show B.card - r₀ * q ≤ ∑ τ ∈ T.filter (fun τ => q ≤ (cls τ).card), (cls τ).card
    have := sum_filter_add_sum_filter_not T (fun τ => q ≤ (cls τ).card) (fun τ => (cls τ).card); omega
  by_cases hΛ : l ≤ Λ0.card
  · obtain ⟨Λ, hΛs, hΛc⟩ := exists_subset_card_eq hΛ
    refine ⟨Λ, hΛs.trans (filter_subset _ _), hΛc.le, ?_⟩
    rw [hsum Λ]; exact h1.trans ((by simp [hΛc] : l * q = ∑ _ ∈ Λ, q).trans_le (sum_le_sum fun τ hτ => (mem_filter.1 (hΛs hτ)).2))
  · by_contra hno; push_neg at hΛ hno
    have hbig : ∀ τ ∈ Λ0, (cls τ).card < 2 * k₀ := fun τ hτ => by
      have h := hno {τ} (singleton_subset_iff.2 (mem_filter.1 hτ).1) (by simpa using hl)
      rwa [hsum {τ}, sum_singleton] at h
    have : ∑ τ ∈ Λ0, (cls τ).card < l * (2 * k₀) := by
      rcases Λ0.eq_empty_or_nonempty with h | h
      · rw [h, sum_empty]; have : 0 < 2 * k₀ := by by_contra h0; have := hno ∅ (empty_subset _) (by simp); simp at this; omega
        positivity
      · exact (sum_lt_sum_of_nonempty h hbig).trans_le (by simpa using Nat.mul_le_mul_right (2 * k₀) hΛ.le)
    omega

private lemma bic_of_Lambda {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) (hAB : Disjoint A B)
    {k₀ l : ℕ} (Λ : Finset (Finset (Fin n))) (hΛ : Λ.card ≤ l)
    (hD : 2 * k₀ ≤ (B.filter fun v => tr G A v ∈ Λ).card) (hA : 2 ^ l * k₀ ≤ A.card) :
    (completeBipartiteGraph (Fin k₀) (Fin k₀)).IsContained G ∨
      (completeBipartiteGraph (Fin k₀) (Fin k₀)).IsContained Gᶜ := by
  set D := B.filter fun v => tr G A v ∈ Λ
  let p (u : Fin n) := Λ.filter (u ∈ ·)
  obtain ⟨P, -, hP⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := A) (t := Λ.powerset) (f := p) (n := k₀)
    (fun u _ => mem_powerset.2 (filter_subset _ _)) ⟨∅, empty_mem_powerset _⟩
    (by rw [card_powerset]; exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hΛ)).trans hA)
  let E := A.filter fun u => p u = P
  have hsplit := card_filter_add_card_filter_not (s := D) (fun v => tr G A v ∈ P)
  have hdisj {D'} (hD' : D' ⊆ D) : Disjoint E D' :=
    Finset.disjoint_of_subset_left (filter_subset _ _) (Finset.disjoint_of_subset_right (hD'.trans (filter_subset _ _)) hAB)
  by_cases h1 : k₀ ≤ (D.filter fun v => tr G A v ∈ P).card
  · refine Or.inl (bic_of_sets G k₀ E _ (hdisj (filter_subset _ _)) hP h1 fun u hu v hv => ?_)
    have hu' := mem_filter.1 hu; have : tr G A v ∈ p u := hu'.2.symm ▸ (mem_filter.1 hv).2
    exact (mem_filter.1 (mem_filter.1 this).2).2.symm
  · refine Or.inr (bic_of_sets Gᶜ k₀ E (D.filter fun v => tr G A v ∉ P) (hdisj (filter_subset _ _)) hP (by omega) fun u hu v hv => ?_)
    have hu' := mem_filter.1 hu; have hv' := mem_filter.1 hv; have hvD := mem_filter.1 hv'.1
    exact ⟨fun h => Finset.disjoint_left.1 hAB hu'.1 (h ▸ hvD.1), fun ha => hv'.2 (hu'.2 ▸ mem_filter.2 ⟨hvD.2, mem_filter.2 ⟨hu'.1, ha.symm⟩⟩)⟩

theorem main : ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    Erdos1036.NoLargeBiclique G (c * Real.log (n : ℝ)) →
      Erdos1036.HasManyNonIsomorphicInducedSubgraphs G ((2 : ℝ) ^ (δ * (n : ℝ))) := by
  intro c hc
  let q : ℕ := ⌈8 * (c + 1)⌉₊
  have hq : 8 * (c + 1) ≤ (q : ℝ) := Nat.le_ceil _
  have hq0 : (0 : ℝ) < q := by linarith
  refine ⟨1 / (8 * q), by positivity, ?_⟩
  have ev1 : ∀ᶠ n : ℕ in atTop, 24 * (q : ℝ) + c + 10 ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have ev2 : ∀ᶠ n : ℕ in atTop, ‖Real.log n‖ ≤ 1 * ‖(n : ℝ) ^ (1 / 8 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).bound (by norm_num))
  have ev3 : ∀ᶠ n : ℕ in atTop, 4 * c + 8 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [ev1, ev2, ev3, eventually_ge_atTop 1] with n hy hlogy hL hn1 G hbic
  set x : ℝ := (n : ℝ) with hxdef; set y : ℝ := x ^ (1 / 8 : ℝ) with hydef; set L : ℝ := Real.log x with hLdef
  have hx1 : (1 : ℝ) ≤ x := by rw [hxdef]; exact_mod_cast hn1
  have hx0 : (0 : ℝ) < x := by linarith
  have hL0 : 0 ≤ L := Real.log_nonneg hx1
  have hy0 : 0 ≤ y := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL0, abs_of_nonneg hy0, one_mul] at hlogy
  have hLy : L ≤ y := hlogy
  have hy8 : y ^ 8 = x := by rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hsq : Real.sqrt x = y ^ 4 := by rw [← hy8, show (8 : ℕ) = 4 * 2 by rfl, pow_mul, Real.sqrt_sq (by positivity)]
  have hy4 : x ^ (1 / 4 : ℝ) = y ^ 2 := by rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hy1 : 1 ≤ y := by linarith
  set a : ℕ := ⌊Real.sqrt x⌋₊
  have ha1 : (a : ℝ) ≤ y ^ 4 := hsq ▸ Nat.floor_le (Real.sqrt_nonneg _)
  have ha2 : y ^ 4 - 1 < (a : ℝ) := hsq ▸ Nat.sub_one_lt_floor _
  have hy4ge : y ^ 4 ≤ y ^ 8 := pow_le_pow_right₀ hy1 (by norm_num)
  have han : a ≤ n := by exact_mod_cast (show (a : ℝ) ≤ n by rw [← hxdef]; linarith)
  set A : Finset (Fin n) := (Finset.univ : Finset (Fin a)).map (Fin.castLEEmb han)
  have hAc : A.card = a := by simp [A]
  set B : Finset (Fin n) := Finset.univ \ A
  have hBc : B.card = n - a := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hAc]
  have hAB : Disjoint A B := disjoint_sdiff
  set k₀ : ℕ := ⌊c * L⌋₊ + 1 with hk₀
  have hk1 : c * L < (k₀ : ℝ) := by rw [hk₀]; push_cast; exact Nat.lt_floor_add_one _
  have hk2 : (k₀ : ℝ) ≤ c * L + 1 := by rw [hk₀]; push_cast; linarith [Nat.floor_le (show 0 ≤ c * L by positivity)]
  set l : ℕ := ⌊L / 4⌋₊ with hldef
  have hl1 : (l : ℝ) ≤ L / 4 := Nat.floor_le (by positivity)
  have hl2 : L / 4 - 1 < (l : ℝ) := Nat.sub_one_lt_floor _
  set r₀ : ℕ := ⌊x / (4 * q)⌋₊
  have hr1 : (r₀ : ℝ) ≤ x / (4 * q) := Nat.floor_le (by positivity)
  have hr2 : x / (4 * q) - 1 < (r₀ : ℝ) := Nat.sub_one_lt_floor _
  clear_value r₀ l k₀ B A a
  have hl : 1 ≤ l := by rw [hldef]; exact Nat.le_floor (by push_cast; linarith)
  have h1 : 2 * k₀ ≤ l * q := by
    have : (2 * k₀ : ℝ) ≤ (l : ℝ) * q := by
      have := mul_le_mul hl2.le hq (by positivity) (Nat.cast_nonneg l); nlinarith only [this, hk2, hL, hc]
    exact_mod_cast this
  have h2 : r₀ * q + l * (2 * k₀) ≤ B.card := by
    rw [hBc]
    have hrq : (r₀ : ℝ) * q ≤ x / 4 := (mul_le_mul_of_nonneg_right hr1 hq0.le).trans_eq (by field_simp)
    have hlk : (l : ℝ) * (2 * k₀) ≤ (L / 4) * (2 * (c * L + 1)) := mul_le_mul hl1 (by linarith) (by positivity) (by positivity)
    have hL2 : (L / 4) * (2 * (c * L + 1)) ≤ (c + 1) * y ^ 2 := by have := pow_le_pow_left₀ hL0 hLy 2; nlinarith only [this, hL, hc]
    have hy6 : (c + 1) * y ^ 2 ≤ y ^ 8 / 8 := by
      have e2 : y ^ 3 ≤ y ^ 8 := pow_le_pow_right₀ hy1 (by norm_num)
      have e4 : (c + 1) * y ^ 2 ≤ (y / 8) * y ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg y)
      nlinarith only [e2, e4]
    have hy48 : y ^ 4 ≤ y ^ 8 / 8 := by
      have e0 : (2 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      have : 8 * y ^ 4 ≤ y ^ 4 * y ^ 4 := mul_le_mul_of_nonneg_right (by norm_num at e0; linarith) (by positivity)
      nlinarith only [this]
    have : ((r₀ * q + l * (2 * k₀) : ℕ) : ℝ) ≤ ((n - a : ℕ) : ℝ) := by
      rw [Nat.cast_sub han]; push_cast; rw [← hxdef]; linarith
    exact_mod_cast this
  have hA : 2 ^ l * k₀ ≤ A.card := by
    rw [hAc]
    have h2l : (2 : ℝ) ^ l ≤ y ^ 2 := by
      rw [← hy4, Real.rpow_def_of_pos hx0]
      calc (2 : ℝ) ^ l ≤ Real.exp 1 ^ l := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) l
        _ = Real.exp l := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ Real.exp (L * (1 / 4)) := Real.exp_le_exp.2 (by linarith)
    have : ((2 ^ l * k₀ : ℕ) : ℝ) ≤ a := by
      push_cast
      have e2 : (2 : ℝ) ^ l * k₀ ≤ y ^ 2 * (c * y + 1) := mul_le_mul h2l (by linarith [mul_le_mul_of_nonneg_left hLy hc.le]) (by positivity) (by positivity)
      have f1 : c * y + 2 ≤ y ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right (show c + 2 ≤ y by linarith) hy0, hy1]
      have f2 : y ^ 2 * (c * y + 2) ≤ y ^ 2 * y ^ 2 := mul_le_mul_of_nonneg_left f1 (sq_nonneg y)
      have f3 : 1 ≤ y ^ 2 := one_le_pow₀ hy1
      nlinarith only [e2, f2, f3, ha2]
    exact_mod_cast this
  let T := B.image (tr G A)
  by_cases hT : r₀ ≤ T.card
  · haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    choose! w hwB hwt using fun τ (hτ : τ ∈ T) => mem_image.1 hτ
    let C := T.image w
    have hCc : C.card = T.card := card_image_of_injOn fun τ hτ τ' hτ' h => by rw [← hwt τ hτ, ← hwt τ' hτ', h]
    have hCB : C ⊆ B := fun _ hv => by obtain ⟨τ, hτ, rfl⟩ := mem_image.1 hv; exact hwB τ hτ
    have htr : ∀ y ∈ C, ∀ z ∈ C, (∀ a ∈ A, G.Adj y a ↔ G.Adj z a) → y = z := fun y hy z hz hyz => by
      obtain ⟨τ, hτ, rfl⟩ := mem_image.1 hy; obtain ⟨τ', hτ', rfl⟩ := mem_image.1 hz
      have : tr G A (w τ) = tr G A (w τ') := filter_congr fun a ha => hyz a ha
      rw [hwt τ hτ, hwt τ' hτ'] at this; rw [this]
    obtain ⟨S, hS, hSc⟩ := rigid G (by omega) A C (Finset.disjoint_of_subset_right hCB hAB) htr
    refine ⟨S, hS, ?_⟩
    refine le_trans ?_ ((div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hCc ▸ hT)) (by positivity)).trans hSc)
    rw [hAc, le_div_iff₀ (by positivity)]
    have hxa : x ^ a = Real.exp (a * L) := by rw [← Real.exp_log (pow_pos hx0 a), Real.log_pow]
    have h2r : (2 : ℝ) ^ r₀ = Real.exp (r₀ * Real.log 2) := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [← hxdef, hxa, h2r, Real.rpow_def_of_pos (by norm_num), ← Real.exp_add, Real.exp_le_exp]
    have l2a := Real.log_two_gt_d9; have l2b := Real.log_two_lt_d9
    have haL : (a : ℝ) * L ≤ y ^ 5 := (mul_le_mul ha1 hLy hL0 (by positivity)).trans_eq (by ring)
    have hkey : y ^ 5 + Real.log 2 ≤ x * Real.log 2 / (8 * q) := by
      rw [← hy8, le_div_iff₀ (by positivity)]
      have e1 : 24 * (q : ℝ) ≤ y ^ 3 := by have := pow_le_pow_right₀ hy1 (show 1 ≤ 3 by norm_num); rw [pow_one] at this; linarith
      have e4 : y ^ 5 * (24 * q) ≤ y ^ 5 * y ^ 3 := mul_le_mul_of_nonneg_left e1 (by positivity)
      have e6 : y ^ 5 * (24 * q) * Real.log 2 ≤ y ^ 5 * y ^ 3 * Real.log 2 := mul_le_mul_of_nonneg_right e4 (by linarith)
      have e7 : y ^ 5 * q * 0.69 ≤ y ^ 5 * q * Real.log 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e8 : 1 * (q : ℝ) ≤ y ^ 5 * q := mul_le_mul_of_nonneg_right (one_le_pow₀ hy1) hq0.le
      have e9 : Real.log 2 * (1 * q) ≤ Real.log 2 * (y ^ 5 * q) := mul_le_mul_of_nonneg_left e8 (by linarith)
      nlinarith only [e6, e7, e9]
    have hr3 := mul_le_mul_of_nonneg_right hr2.le (by linarith : 0 ≤ Real.log 2)
    have : Real.log 2 * (1 / (8 * (q : ℝ)) * x) = x * Real.log 2 / (8 * q) := by field_simp
    have : (x / (4 * q) - 1) * Real.log 2 = 2 * (x * Real.log 2 / (8 * q)) - Real.log 2 := by field_simp; ring
    linarith
  · push_neg at hT
    obtain ⟨Λ, -, hΛc, hD⟩ := few_classes G A B hl hT h1 h2
    have := hbic k₀ (bic_of_Lambda G A B hAB Λ hΛc hD hA)
    have : (0 : ℝ) ≤ c * L := by positivity
    linarith

end OMA.E1036

theorem OMA.solution : type_of% @Erdos1036.erdos_1036.variants.erdos_hajnal := OMA.E1036.main
