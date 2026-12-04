import FormalConjectures.GreensOpenProblems.«76»
import Mathlib.Analysis.Complex.ExponentialBounds

namespace OMA.G76
open Finset
open scoped Classical

private noncomputable abbrev strip {α : Type*} (A : Finset α) (y : α → ℝ) (c d : ℝ) := A.filter fun q => c ≤ y q ∧ y q ≤ d

private theorem one_sided {α : Type*} [DecidableEq α] (A : Finset α) (x y : α → ℝ) (t : ℕ) (ht : 0 < t) :
    ∃ W : Finset (Finset α), W.card ≤ t * A.card ∧ (∀ U ∈ W, U ⊆ A ∧ U.card = t) ∧
      ∀ b c d : ℝ, t ≤ (A.filter fun q => x q ≤ b ∧ c ≤ y q ∧ y q ≤ d).card →
        ∃ U ∈ W, U ⊆ A.filter fun q => x q ≤ b ∧ c ≤ y q ∧ y q ≤ d := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases he : A.Nonempty
    · obtain ⟨p, hp, hmax⟩ := A.exists_max_image x he
      let B := A.erase p; have hs : B ⊂ A := erase_ssubset hp
      obtain ⟨V, hV, hVmem, hcover⟩ := ih B hs
      let U := A.powerset.filter fun S => S.card = t ∧ p ∈ S ∧ ∃ c d : ℝ, S = strip A y c d
      have hUc : U.card ≤ t := by
        let f (S : Finset α) := (S.filter fun q => y q < y p).card
        have hmem : ∀ S ∈ U, f S ∈ range t := fun S hS => by
          obtain ⟨_, hc, hp', _⟩ := mem_filter.1 hS; rw [mem_range, ← hc]
          exact card_lt_card ⟨filter_subset _ _, fun h => (mem_filter.1 (h hp')).2.false⟩
        have hinj : Set.InjOn f U := fun S hS T hT heq => by
          obtain ⟨_, hc, hp1, c, d, rfl⟩ := mem_filter.1 hS; obtain ⟨_, hc', hp2, c', d', rfl⟩ := mem_filter.1 hT
          let low := fun q => y q < y p
          have h1 := (mem_filter.1 hp1).2; have h2 := (mem_filter.1 hp2).2
          have eq_n : ∀ {X Y : Finset α}, (X ⊆ Y ∨ Y ⊆ X) → X.card = Y.card → X = Y :=
            fun h c => h.elim (fun h => eq_of_subset_of_card_le h c.ge) (fun h => (eq_of_subset_of_card_le h c.le).symm)
          have hL : (strip A y c d).filter low = (strip A y c' d').filter low := eq_n ((le_total c c').elim
            (fun h => Or.inr fun q hq => by simp only [strip, mem_filter] at hq ⊢; exact ⟨⟨hq.1.1, h.trans hq.1.2.1, hq.2.le.trans h1.2⟩, hq.2⟩)
            (fun h => Or.inl fun q hq => by simp only [strip, mem_filter] at hq ⊢; exact ⟨⟨hq.1.1, h.trans hq.1.2.1, hq.2.le.trans h2.2⟩, hq.2⟩)) heq
          have hU' : (strip A y c d).filter (fun q => ¬low q) = (strip A y c' d').filter (fun q => ¬low q) := eq_n ((le_total d d').elim
            (fun h => Or.inl fun q hq => by simp only [strip, low, mem_filter, not_lt] at hq ⊢; exact ⟨⟨hq.1.1, h2.1.trans hq.2, hq.1.2.2.trans h⟩, hq.2⟩)
            (fun h => Or.inr fun q hq => by simp only [strip, low, mem_filter, not_lt] at hq ⊢; exact ⟨⟨hq.1.1, h1.1.trans hq.2, hq.1.2.2.trans h⟩, hq.2⟩)) <| by
            have := card_filter_add_card_filter_not (s := strip A y c d) low
            have := card_filter_add_card_filter_not (s := strip A y c' d') low; rw [hL] at *; omega
          ext q; by_cases hq : low q
          · simpa [hq] using Finset.ext_iff.1 hL q
          · simpa [hq] using Finset.ext_iff.1 hU' q
        simpa using card_le_card_of_injOn f hmem hinj
      refine ⟨V ∪ U, ?_, fun S hS => (mem_union.1 hS).elim (fun h => ⟨(hVmem S h).1.trans hs.le, (hVmem S h).2⟩)
          (fun h => ⟨mem_powerset.1 (mem_filter.1 h).1, (mem_filter.1 h).2.1⟩), fun b c d hbig => ?_⟩
      · rw [← card_erase_add_one hp, Nat.mul_succ]; exact (card_union_le _ _).trans (Nat.add_le_add hV hUc)
      · by_cases hsm : t ≤ (B.filter fun q => x q ≤ b ∧ c ≤ y q ∧ y q ≤ d).card
        · obtain ⟨S, hS, hsub⟩ := hcover b c d hsm
          exact ⟨S, mem_union_left _ hS, hsub.trans fun q hq => mem_filter.2 ⟨hs.le (mem_filter.1 hq).1, (mem_filter.1 hq).2⟩⟩
        · have hbox : B.filter (fun q => x q ≤ b ∧ c ≤ y q ∧ y q ≤ d) = (A.filter fun q => x q ≤ b ∧ c ≤ y q ∧ y q ≤ d).erase p := by ext q; simp [B, and_assoc]
          rw [hbox] at hsm
          have hpm : p ∈ A.filter fun q => x q ≤ b ∧ c ≤ y q ∧ y q ≤ d := by by_contra h; rw [erase_eq_of_notMem h] at hsm; omega
          have hpcard := card_erase_add_one hpm; have hpval := (mem_filter.1 hpm).2.1
          have hstrip : A.filter (fun q => x q ≤ b ∧ c ≤ y q ∧ y q ≤ d) = strip A y c d := by
            ext q; simp only [strip, mem_filter]; exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hmax _ h.1).trans hpval, h.2⟩⟩
          exact ⟨_, mem_union_right _ (mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), by omega, hpm, c, d, hstrip⟩), Subset.rfl⟩
    · rw [not_nonempty_iff_eq_empty.1 he]; exact ⟨∅, by simp, by simp, by simp [ht.ne']⟩

private abbrev Point := ℝ × ℝ
private def slice (right : Bool) (c lo hi : ℝ) (p : Point) : Prop := (if right then c ≤ p.1 else p.1 ≤ c) ∧ lo ≤ p.2 ∧ p.2 ≤ hi

private theorem depth_bound (t : ℕ) (ht : 0 < t) :
    ∀ d (A : Finset Point), A.card ≤ 2 ^ d → ∃ W : Finset (Finset Point),
      W.card ≤ 2 * t * A.card * d ∧ (∀ X ∈ W, X ⊆ A ∧ X.card = t) ∧
      ∀ a b : Point, 2 * t ≤ (A.filter (· ∈ Set.Icc a b)).card → ∃ X ∈ W, ∀ p ∈ X, p ∈ Set.Icc a b := by
  have side (A : Finset Point) (right : Bool) : ∃ W : Finset (Finset Point), W.card ≤ 2 * t * A.card ∧
      (∀ X ∈ W, X ⊆ A ∧ X.card = t) ∧ ∀ c lo hi : ℝ, t ≤ (A.filter (slice right c lo hi)).card → ∃ X ∈ W, ∀ p ∈ X, slice right c lo hi p := by
    cases right
    · obtain ⟨V, hV, hVm, hVc⟩ := one_sided A Prod.fst Prod.snd t ht
      refine ⟨V, by nlinarith, hVm, fun c lo hi h => ?_⟩
      obtain ⟨U, hU, hs⟩ := hVc c lo hi (by convert h using 2; ext p; simp [slice])
      exact ⟨U, hU, fun p hp => (mem_filter.1 (hs hp)).2⟩
    · obtain ⟨V, hV, hVm, hVc⟩ := one_sided A (fun p => -p.1) Prod.snd t ht
      refine ⟨V, by nlinarith, hVm, fun c lo hi h => ?_⟩
      have h' : t ≤ (A.filter fun q => -q.1 ≤ -c ∧ lo ≤ q.2 ∧ q.2 ≤ hi).card := by convert h using 2; ext p; simp [slice]
      obtain ⟨U, hU, hs⟩ := hVc (-c) lo hi h'
      exact ⟨U, hU, fun p hp => by have := (mem_filter.1 (hs hp)).2; simpa [slice] using this⟩
  intro d; induction d with
  | zero => intro A h; exact ⟨∅, by simp, by simp, fun a b hab => by have := card_filter_le A (· ∈ Set.Icc a b); simp at h; omega⟩
  | succ d ih =>
    intro A h
    by_cases hsm : A.card ≤ 2 ^ d
    · obtain ⟨W, hW, hgood, hcov⟩ := ih A hsm; exact ⟨W, hW.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)), hgood, hcov⟩
    have hsplit : ∃ L R : Finset Point, L ∪ R = A ∧ Disjoint L R ∧ L.card = 2 ^ d ∧ R.card = A.card - 2 ^ d ∧ ∀ p ∈ L, ∀ q ∈ R, p.1 ≤ q.1 := by
      let B := A.image toLex; let e := B.orderIsoOfFin (k := A.card) (card_image_of_injective _ toLex.injective)
      let f (j : Fin A.card) := ofLex (e j).val; let j : Fin A.card := ⟨2 ^ d, by omega⟩; let L := (Iio j).image f
      have hsub : L ⊆ A := fun _ hp => by obtain ⟨k, _, rfl⟩ := mem_image.1 hp; obtain ⟨_, hp, he⟩ := mem_image.1 (e k).2; change ofLex (e k).val ∈ A; rwa [← he]
      have hcard : L.card = 2 ^ d := by
        have hf : Function.Injective f := ofLex.injective.comp (Subtype.val_injective.comp e.injective)
        rw [show L = (Iio j).image f from rfl, card_image_of_injective _ hf]; exact Fin.card_Iio _
      refine ⟨L, A \ L, union_sdiff_of_subset hsub, disjoint_sdiff, hcard, by rw [card_sdiff_of_subset hsub, hcard], fun p hp q hq => ?_⟩
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hp; obtain ⟨hqA, hqL⟩ := mem_sdiff.1 hq
      let u := e.symm ⟨toLex q, mem_image_of_mem _ hqA⟩
      have hu : f u = q := congrArg (fun v : B => ofLex v.val) (e.apply_symm_apply _)
      have hju : j ≤ u := by by_contra! hlt; exact hqL (mem_image.2 ⟨u, mem_Iio.2 hlt, hu⟩)
      rw [← hu]; exact Prod.Lex.monotone_fst_ofLex (e.monotone ((mem_Iio.1 hk).le.trans hju))
    obtain ⟨L, R, hunion, hdisj, hL, hR, hord⟩ := hsplit
    have hsL : L ⊆ A := hunion ▸ subset_union_left; have hsR : R ⊆ A := hunion ▸ subset_union_right
    have hsum : L.card + R.card = A.card := by rw [← card_union_of_disjoint hdisj, hunion]
    obtain ⟨WL, hl, hgl, hcl⟩ := ih L hL.le
    obtain ⟨WR, hr, hgr, hcr⟩ := ih R (by rw [pow_succ] at h; omega)
    obtain ⟨UL, hul, hgul, hcul⟩ := side L true; obtain ⟨UR, hur, hgur, hcur⟩ := side R false
    refine ⟨(WL ∪ WR) ∪ (UL ∪ UR), ?_, fun X hX => ?_, fun a b hab => ?_⟩
    · calc ((WL ∪ WR) ∪ (UL ∪ UR)).card ≤ (WL.card + WR.card) + (UL.card + UR.card) :=
            (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))
        _ ≤ (2 * t * L.card * d + 2 * t * R.card * d) + (2 * t * L.card + 2 * t * R.card) := by omega
        _ = 2 * t * A.card * (d + 1) := by rw [← hsum]; ring
    · simp only [mem_union] at hX; rcases hX with (h | h) | (h | h)
      · exact ⟨(hgl X h).1.trans hsL, (hgl X h).2⟩
      · exact ⟨(hgr X h).1.trans hsR, (hgr X h).2⟩
      · exact ⟨(hgul X h).1.trans hsL, (hgul X h).2⟩
      · exact ⟨(hgur X h).1.trans hsR, (hgur X h).2⟩
    · let rl := L.filter (· ∈ Set.Icc a b); let rr := R.filter (· ∈ Set.Icc a b)
      have hrect : 2 * t ≤ rl.card + rr.card := by rw [← hunion, filter_union] at hab; exact hab.trans (card_union_le _ _)
      by_cases hleft : 2 * t ≤ rl.card
      · obtain ⟨X, hX, hsub⟩ := hcl a b hleft; exact ⟨X, by simp [hX], hsub⟩
      by_cases hright : 2 * t ≤ rr.card
      · obtain ⟨X, hX, hsub⟩ := hcr a b hright; exact ⟨X, by simp [hX], hsub⟩
      by_cases heavy : t ≤ rl.card
      · obtain ⟨q, hq⟩ := card_pos.1 (by omega : 0 < rr.card); obtain ⟨hqR, hqbox⟩ := mem_filter.1 hq
        have hslice : rl ⊆ L.filter (slice true a.1 a.2 b.2) := fun _ hp => let ⟨hpL, hpb⟩ := mem_filter.1 hp; mem_filter.2 ⟨hpL, hpb.1.1, hpb.1.2, hpb.2.2⟩
        obtain ⟨X, hX, hsub⟩ := hcul a.1 a.2 b.2 (heavy.trans (card_le_card hslice))
        exact ⟨X, by simp [hX], fun p hp => let ⟨hx, hy, hz⟩ := hsub p hp; ⟨⟨hx, hy⟩, ⟨(hord p ((hgul X hX).1 hp) q hqR).trans hqbox.2.1, hz⟩⟩⟩
      · obtain ⟨q, hq⟩ := card_pos.1 (by omega : 0 < rl.card); obtain ⟨hqL, hqbox⟩ := mem_filter.1 hq
        have hslice : rr ⊆ R.filter (slice false b.1 a.2 b.2) := fun _ hp => let ⟨hpR, hpb⟩ := mem_filter.1 hp; mem_filter.2 ⟨hpR, hpb.2.1, hpb.1.2, hpb.2.2⟩
        obtain ⟨X, hX, hsub⟩ := hcur b.1 a.2 b.2 ((by omega : t ≤ rr.card).trans (card_le_card hslice))
        exact ⟨X, by simp [hX], fun p hp => let ⟨hx, hy, hz⟩ := hsub p hp; ⟨⟨hqbox.1.1.trans (hord q hqL p ((hgur X hX).1 hp)), hy⟩, ⟨hx, hz⟩⟩⟩

private theorem alteration {α : Type*} [Fintype α] [DecidableEq α] (W : Finset (Finset α)) (t : ℕ) (ht : 0 < t)
    (sz : ∀ w ∈ W, w.card = t) (small : 4 * W.card * 3 ^ t ≤ Fintype.card α * 4 ^ t) :
    ∃ H : Finset α, 2 * H.card ≤ Fintype.card α ∧ ∀ w ∈ W, ∃ x ∈ H, x ∈ w := by
  by_cases hw : W.Nonempty
  swap
  · exact ⟨∅, by simp, fun w hm => (hw ⟨w, hm⟩).elim⟩
  obtain ⟨w₀, hw₀⟩ := hw; let n := Fintype.card α
  have htn : t ≤ n := (sz w₀ hw₀).symm ▸ w₀.card_le_univ; have hn : 1 ≤ n := by omega
  have color_count (w : Finset α) (C : Finset (Fin 4)) :
      (univ.filter fun f : α → Fin 4 => ∀ x ∈ w, f x ∈ C).card = C.card ^ w.card * 4 ^ (n - w.card) := by
    let opts (x : α) : Finset (Fin 4) := if x ∈ w then C else univ
    have eq : (univ.filter fun f : α → Fin 4 => ∀ x ∈ w, f x ∈ C) = Fintype.piFinset opts := by
      ext f; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      exact ⟨fun h x => by by_cases hx : x ∈ w; simpa [opts, hx] using h x hx; simp [opts, hx],
        fun h x hx => by simpa only [opts, if_pos hx] using h x⟩
    rw [eq, Fintype.card_piFinset]
    simp_rw [show ∀ x, (opts x).card = if x ∈ w then C.card else 4 from fun x => by by_cases h : x ∈ w <;> simp [opts, h]]
    rw [prod_ite]; simp [show (univ.filter fun x => x ∉ w) = wᶜ by ext; simp, card_compl, n]
  let sample (f : α → Fin 4) := univ.filter fun x => f x = 0
  let misses (f : α → Fin 4) := W.filter fun w => ∀ x ∈ w, f x ≠ 0
  have hs : ∑ f, (sample f).card = n * 4 ^ (n - 1) := calc
    _ = ∑ x : α, (univ.filter fun f : α → Fin 4 => f x = 0).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (f : α → Fin 4) (x : α) => f x = 0)
    _ = ∑ _ : α, 4 ^ (n - 1) := sum_congr rfl fun x _ => by simpa [n] using color_count ({x} : Finset α) ({0} : Finset (Fin 4))
    _ = _ := by simp [n]
  have hm : ∑ f, (misses f).card = W.card * (3 ^ t * 4 ^ (n - t)) := calc
    _ = ∑ w ∈ W, (univ.filter fun f : α → Fin 4 => ∀ x ∈ w, f x ≠ 0).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (f : α → Fin 4) (w : Finset α) => ∀ x ∈ w, f x ≠ 0)
    _ = ∑ _ ∈ W, 3 ^ t * 4 ^ (n - t) := sum_congr rfl fun w hw => by simpa [n, sz w hw] using color_count w (univ.erase (0 : Fin 4))
    _ = _ := by simp
  have power : 4 ^ t * 4 ^ (n - t) = (4 : ℕ) ^ n := by rw [← pow_add]; congr 1; omega
  have power₁ : 4 * 4 ^ (n - 1) = (4 : ℕ) ^ n := by rw [← pow_succ']; congr 1; omega
  have total : ∑ f : α → Fin 4, 2 * ((sample f).card + (misses f).card) ≤ ∑ _ : α → Fin 4, n := by
    rw [← mul_sum, sum_add_distrib, hs, hm]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    have h := Nat.mul_le_mul_right (4 ^ (n - t)) small; change _ ≤ 4 ^ n * n
    nlinarith only [h, congrArg (· * n) power, congrArg (· * n) power₁]
  obtain ⟨f, _, hf⟩ := exists_le_of_sum_le (s := (univ : Finset (α → Fin 4))) univ_nonempty total
  have witness : ∀ w : misses f, (w.val : Finset α).Nonempty := fun w => card_pos.1 ((sz w.val (mem_filter.1 w.2).1).symm ▸ ht)
  let added := (univ : Finset (misses f)).image fun w => Classical.choose (witness w)
  refine ⟨sample f ∪ added, ?_, fun w hw => ?_⟩
  · have := card_union_le (sample f) added; have : added.card ≤ (misses f).card := card_image_le.trans_eq (by simp); omega
  · by_cases bad : ∀ x ∈ w, f x ≠ 0
    · let j : misses f := ⟨w, mem_filter.2 ⟨hw, bad⟩⟩
      exact ⟨Classical.choose (witness j), mem_union_right _ (mem_image_of_mem _ (mem_univ j)), Classical.choose_spec (witness j)⟩
    · push Not at bad; obtain ⟨x, hx, hzero⟩ := bad; exact ⟨x, mem_union_left _ (mem_filter.2 ⟨mem_univ _, hzero⟩), hx⟩

private theorem threshold : ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → ∃ t : ℕ, 0 < t ∧
    8 * t * (Nat.log2 n + 1) * 3 ^ t ≤ 4 ^ t ∧ 2 * t ≤ ⌈C * Real.log (Real.log n)⌉₊ := by
  let c₀ := Real.log (Real.log 3)
  have three : 1 < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have base : 0 < c₀ := Real.log_pos three
  refine ⟨600 / c₀ + 240, fun n hn => ?_⟩
  let d := Nat.log2 n + 1; let l := Nat.log2 d + 1; let t := 60 * l
  have hl : 1 ≤ l := by simp [l]
  have h₂ : d ≤ 2 ^ l := by dsimp [l]; rw [Nat.log2_eq_log_two]; exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d).le
  refine ⟨t, by dsimp [t]; omega, ?_, ?_⟩
  · have cmp : 8 * t * d ≤ 2 ^ (20 * l) := calc
      8 * t * d = 480 * (l * d) := by dsimp [t]; ring
      _ ≤ 2 ^ 9 * (2 ^ l * 2 ^ l) := Nat.mul_le_mul (by decide) (Nat.mul_le_mul Nat.lt_two_pow_self.le h₂)
      _ = 2 ^ (9 + (l + l)) := by rw [pow_add 2 9 (l + l), pow_add 2 l l]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    refine (Nat.mul_le_mul_right _ cmp).trans ?_
    change 2 ^ (20 * l) * 3 ^ (60 * l) ≤ 4 ^ (60 * l)
    rw [show 60 * l = 3 * (20 * l) by omega, pow_mul 3 3 (20 * l), pow_mul 4 3 (20 * l), ← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  · have logn : 1 ≤ Real.log n := three.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
    have ll : c₀ ≤ Real.log (Real.log n) := Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
    have ln2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have logB (a : ℕ) : (Nat.log2 a : ℝ) ≤ 2 * Real.log a := (Real.log2_le_logb a).trans <| by
      rw [Real.logb, div_le_iff₀ (by linarith)]
      nlinarith [Real.log_natCast_nonneg a, mul_nonneg (Real.log_natCast_nonneg a) (sub_nonneg.2 ln2.le)]
    have hd : (d : ℝ) ≤ 3 * Real.log n := by dsimp [d]; push_cast; linarith [logB n]
    have hlogd := Real.log_le_log (by exact_mod_cast (by dsimp [d]; omega : 0 < d)) hd
    rw [Real.log_mul (by norm_num) (by linarith : Real.log (n : ℝ) ≠ 0)] at hlogd
    have llbound : (l : ℝ) ≤ 5 + 2 * Real.log (Real.log n) := by dsimp [l]; push_cast; linarith [logB d, Real.log_three_lt_d9]
    have large : 600 ≤ (600 / c₀) * Real.log (Real.log n) := (div_mul_cancel₀ _ base.ne').symm.trans_le (mul_le_mul_of_nonneg_left ll (by positivity))
    refine (Nat.cast_le (α := ℝ)).1 (le_trans ?_ (Nat.le_ceil _))
    dsimp [t]; push_cast; nlinarith only [llbound, large]

end OMA.G76

open Finset OMA.G76 in
theorem OMA.solution : type_of% @Green76.green_76.variants.subset_log_log := by
  classical
  obtain ⟨C, hC⟩ := threshold
  refine ⟨C, fun A hn => ?_⟩
  obtain ⟨t, ht, small, hth⟩ := hC A.card hn
  obtain ⟨W, cardW, sizes, covers⟩ := depth_bound t ht (A.card.log2 + 1) A (by rw [Nat.log2_eq_log_two]; exact (Nat.lt_pow_succ_log_self (by decide) _).le)
  let restr (w : Finset (ℝ × ℝ)) : Finset A := w.subtype (· ∈ A)
  let V := W.image restr
  have sz : ∀ v ∈ V, v.card = t := fun _ hv => by
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hv; obtain ⟨hsub, hcard⟩ := sizes w hw
    simpa only [restr, card_subtype, filter_eq_self.2 hsub] using hcard
  have prob : 4 * V.card * 3 ^ t ≤ Fintype.card A * 4 ^ t := calc
    4 * V.card * 3 ^ t ≤ 4 * (2 * t * A.card * (A.card.log2 + 1)) * 3 ^ t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_image_le.trans cardW))
    _ = A.card * (8 * t * (A.card.log2 + 1) * 3 ^ t) := by ring
    _ ≤ _ := by simpa only [Fintype.card_coe] using Nat.mul_le_mul_left A.card small
  obtain ⟨H, hsize, hits⟩ := alteration V t ht sz prob
  refine ⟨H.image Subtype.val, fun _ hp => let ⟨j, _, h⟩ := mem_image.1 hp; h ▸ j.2,
    by have : (H.image Subtype.val).card ≤ H.card := card_image_le; simp only [Fintype.card_coe] at hsize; omega, fun a b hrect => ?_⟩
  obtain ⟨w, hw, hrectw⟩ := covers a b (hth.trans hrect)
  obtain ⟨p, hp, hpw⟩ := hits (restr w) (mem_image_of_mem _ hw)
  exact ⟨p.1, mem_image_of_mem _ hp, hrectw p.1 (mem_subtype.1 hpw)⟩
