import FormalConjectures.ErdosProblems.«603»

namespace OMA.E603
open Set Function Cardinal Ordinal

section Tree
variable {α κ : Type} [LinearOrder α] [WellFoundedLT α] (c : α → α → κ)

private noncomputable def cl : α → Set α :=
  WellFounded.fix wellFounded_lt fun x ih => {y | ∃ h : y < x, ∀ z ∈ ih y h, c z y = c z x}

private lemma mem_cl {x y : α} : y ∈ cl c x ↔ ∃ _ : y < x, ∀ z ∈ cl c y, c z y = c z x := by
  rw [cl, WellFounded.fix_eq]; rfl

private lemma cl_lt {x y : α} (h : y ∈ cl c x) : y < x := ((mem_cl c).1 h).choose
private lemma cl_eq {x y z : α} (hy : y ∈ cl c x) (hz : z ∈ cl c y) : c z y = c z x := ((mem_cl c).1 hy).choose_spec z hz

private lemma cl_trans {x y z : α} (hzy : z ∈ cl c y) (hyx : y ∈ cl c x) : z ∈ cl c x := by
  refine wellFounded_lt.induction x (C := fun x => ∀ {y z}, z ∈ cl c y → y ∈ cl c x → z ∈ cl c x) ?_ hzy hyx
  intro x ih y z hzy hyx
  exact (mem_cl c).2 ⟨(cl_lt c hzy).trans (cl_lt c hyx), fun w hw => (cl_eq c hzy hw).trans (cl_eq c hyx (ih y (cl_lt c hyx) hw hzy))⟩

private lemma cl_of_lt {x a b : α} (ha : a ∈ cl c x) (hb : b ∈ cl c x) (hab : a < b) : a ∈ cl c b := by
  refine wellFounded_lt.induction a (C := fun a => ∀ {x b}, a ∈ cl c x → b ∈ cl c x → a < b → a ∈ cl c b) ?_ ha hb hab
  intro a ih x b ha hb hab
  exact (mem_cl c).2 ⟨hab, fun z hz => (cl_eq c ha hz).trans (cl_eq c hb (ih z (cl_lt c hz) (cl_trans c hz ha) hb ((cl_lt c hz).trans hab))).symm⟩

private noncomputable def rk (x : α) : Ordinal := Ordinal.type ((· < ·) : cl c x → cl c x → Prop)

private lemma rk_eq {x y : α} (hy : y ∈ cl c x) : rk c y = Ordinal.typein ((· < ·) : cl c x → cl c x → Prop) ⟨y, hy⟩ := by
  let e : ((· < ·) : cl c y → cl c y → Prop) ≃r ((· < ·) : Iio (⟨y, hy⟩ : cl c x) → Iio (⟨y, hy⟩ : cl c x) → Prop) :=
    { toFun := fun z => ⟨⟨z, cl_trans c z.2 hy⟩, cl_lt c z.2⟩
      invFun := fun z => ⟨z.1.1, cl_of_lt c z.1.2 hy z.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := by intro _ _; rfl }
  rw [rk, e.ordinalType_congr, Ordinal.type_Iio_lt]

private noncomputable def bz (x : α) (i : Iio (rk c x)) : α := (Ordinal.enum ((· < ·) : cl c x → cl c x → Prop) i).1
private lemma bz_mem (x : α) (i : Iio (rk c x)) : bz c x i ∈ cl c x := (Ordinal.enum _ i).2
private lemma rk_bz (x : α) (i : Iio (rk c x)) : rk c (bz c x i) = i := by rw [rk_eq c (bz_mem c x i)]; exact Ordinal.typein_enum _ i.2
private lemma rk_lt {x y : α} (hy : y ∈ cl c x) : rk c y < rk c x := by rw [rk_eq c hy]; exact Ordinal.typein_lt_type _ _

private lemma eq_of_rk {x a b : α} (ha : a ∈ cl c x) (hb : b ∈ cl c x) (h : rk c a = rk c b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact ((rk_lt c (cl_of_lt c ha hb hab)).ne h).elim
  · exact hab
  · exact ((rk_lt c (cl_of_lt c hb ha hab)).ne h.symm).elim

private noncomputable def ck (x : α) (i : Iio (rk c x)) : κ := c (bz c x i) x

private lemma ck_eq {x y : α} (hy : y ∈ cl c x) (i : Iio (rk c y)) : ck c y i = ck c x ⟨i, i.2.trans (rk_lt c hy)⟩ := by
  have hm : bz c y i ∈ cl c x := cl_trans c (bz_mem c y i) hy
  have hbz : bz c x ⟨i, i.2.trans (rk_lt c hy)⟩ = bz c y i := eq_of_rk c (bz_mem c x _) hm ((rk_bz c x _).trans (rk_bz c y i).symm)
  unfold ck; rw [hbz]; exact cl_eq c hy (bz_mem c y i)

private noncomputable def bt (σ : Ordinal) (x : {a // rk c a = σ}) (i : Iio σ) : κ := ck c x.1 ⟨i, by rw [x.2]; exact i.2⟩

private lemma bt_inj (σ : Ordinal) : Function.Injective (bt c σ) := by
  refine WellFoundedLT.induction (motive := fun τ => Function.Injective (bt c τ)) σ fun σ ih x y hcode => Subtype.ext ?_
  have hlt : ∀ {u v : {a // rk c a = σ}}, u.1 < v.1 → bt c σ u = bt c σ v → False := fun {u v} huv hcd => by
    have hpred : u.1 ∈ cl c v.1 := (mem_cl c).2 ⟨huv, fun z hz => by
      let τ := rk c z; have hτσ : τ < σ := u.2 ▸ rk_lt c hz
      let w := bz c v.1 ⟨τ, v.2.symm ▸ hτσ⟩
      have hw : w ∈ cl c v.1 := bz_mem c v.1 _; have hwr : rk c w = τ := rk_bz c v.1 _
      have hzw : z = w := congrArg Subtype.val <| ih τ hτσ (a₁ := ⟨z, rfl⟩) (a₂ := ⟨w, hwr⟩) <| funext fun i => by
        let iσ : Iio σ := ⟨i, i.2.trans hτσ⟩
        let iw : Iio (rk c w) := ⟨i, by rw [hwr]; exact i.2⟩
        have h1 : bt c τ ⟨z, rfl⟩ i = ck c u.1 ⟨i, i.2.trans (rk_lt c hz)⟩ := ck_eq c hz i
        have h2 : ck c u.1 ⟨i, i.2.trans (rk_lt c hz)⟩ = bt c σ u iσ := congrArg (ck c u.1) (Subtype.ext rfl)
        have h3 : bt c σ v iσ = ck c v.1 ⟨iw, iw.2.trans (rk_lt c hw)⟩ := congrArg (ck c v.1) (Subtype.ext rfl)
        have h4 : ck c w iw = bt c τ ⟨w, hwr⟩ i := congrArg (ck c w) (Subtype.ext rfl)
        exact h1.trans (h2.trans ((congrFun hcd iσ).trans (h3.trans ((ck_eq c hw iw).symm.trans h4))))
      have ha : c z u.1 = bt c σ u ⟨τ, hτσ⟩ := by
        unfold bt ck; rw [eq_of_rk c (bz_mem c u.1 _) hz (rk_bz c u.1 _)]
      have hb : bt c σ v ⟨τ, hτσ⟩ = c z v.1 := by
        unfold bt ck; rw [eq_of_rk c (bz_mem c v.1 _) hw ((rk_bz c v.1 _).trans hwr.symm), hzw]
      exact ha.trans ((congrFun hcd ⟨τ, hτσ⟩).trans hb)⟩
    have := rk_lt c hpred; rw [u.2, v.2] at this; exact this.false
  rcases lt_trichotomy x.1 y.1 with h | h | h
  · exact (hlt h hcode).elim
  · exact h
  · exact (hlt h hcode.symm).elim

end Tree

private lemma ramsey (κ : Type) :
    let T : Cardinal.{0} := Order.succ (max #κ ℵ₀)
    let V := (Order.succ (T * #(Option κ) ^ T)).ord.ToType
    Infinite V ∧ ∀ c : V → V → κ, ∃ (g : ℕ ↪ V) (k : κ), ∀ m n, m < n → c (g m) (g n) = k := by
  intro T V
  have hκ : #κ < T := (le_max_left _ _).trans_lt (Order.lt_succ _)
  have hT : ℵ₀ ≤ T := (le_max_right _ _).trans (Order.le_succ _)
  have hInf : Infinite V := by
    rw [Cardinal.infinite_iff, mk_toType, card_ord]
    have hpow : 1 ≤ #(Option κ) ^ T := Cardinal.one_le_iff_ne_zero.2 (Cardinal.power_ne_zero T (mk_ne_zero_iff.2 inferInstance))
    have hmul : T ≤ T * #(Option κ) ^ T := by simpa [mul_comm] using mul_le_mul_left hpow T
    exact hT.trans (hmul.trans (Order.le_succ _))
  refine ⟨hInf, fun c => ?_⟩
  have hex : ∃ x : V, T.ord ≤ rk c x := by
    by_contra h; push Not at h
    let enc (x : V) : Iio T.ord × (Iio T.ord → Option κ) :=
      (⟨rk c x, h x⟩, fun i => if hi : i.1 < rk c x then some (ck c x ⟨i.1, hi⟩) else none)
    have hinj : Function.Injective enc := fun x y hxy => by
      have hr : rk c x = rk c y := congrArg (fun q => q.1.1) hxy
      have hc := congrArg Prod.snd hxy
      exact congrArg Subtype.val <| bt_inj c (rk c x) (a₁ := ⟨x, rfl⟩) (a₂ := ⟨y, hr.symm⟩) <| funext fun i => by
        have hi : i.1 < rk c x := i.2
        have hj := congrFun hc ⟨i.1, hi.trans (h x)⟩
        dsimp only [enc] at hj; rw [dif_pos hi, dif_pos (hr ▸ hi)] at hj
        exact Option.some.inj hj
    have hmk : Cardinal.lift.{1, 0} #V ≤ Cardinal.lift.{0, 1} #(Iio T.ord × (Iio T.ord → Option κ)) :=
      Cardinal.lift_mk_le'.2 ⟨⟨enc, hinj⟩⟩
    dsimp only [V] at hmk
    simp only [mk_toType, card_ord, mk_prod, mk_arrow, Cardinal.mk_Iio_ordinal, Cardinal.lift_id'.{0, 1}, Cardinal.lift_id,
      ← Cardinal.lift_power, ← Cardinal.lift_mul] at hmk
    exact not_lt_of_ge (Cardinal.lift_le.1 hmk) (Order.lt_succ _)
  obtain ⟨x, hx⟩ := hex
  let bi (i : Iio T.ord) : Iio (rk c x) := ⟨i.1, i.2.trans_le hx⟩
  let bc (i : Iio T.ord) : ULift.{1, 0} κ := ULift.up (ck c x (bi i))
  haveI : Infinite (Iio T.ord) := Cardinal.infinite_iff.2 (by rw [Cardinal.mk_Iio_ordinal, card_ord]; simpa using Cardinal.lift_le.{1, 0}.2 hT)
  have hsm : #(ULift.{1, 0} κ) < #(Iio T.ord) := by rw [mk_uLift, Cardinal.mk_Iio_ordinal, card_ord]; exact Cardinal.lift_lt.2 hκ
  obtain ⟨k, hk⟩ := Cardinal.exists_infinite_fiber bc hsm
  let raw : ℕ ↪ (bc ⁻¹' {k}) := Infinite.natEmbedding _
  obtain ⟨s, hs⟩ := wellQuasiOrdered_le.exists_monotone_subseq (fun n => (raw n).1 : ℕ → Iio T.ord)
  let q (n) := (raw (s n)).1
  have hq : StrictMono q := fun m n hmn => (hs m n hmn.le).lt_of_ne fun e => hmn.ne (s.injective (raw.injective (Subtype.ext e)))
  have hbz_inj : Function.Injective (bz c x) := fun i j hij => Subtype.ext (by have := congrArg (rk c) hij; simpa [rk_bz c x i, rk_bz c x j] using this)
  let g : ℕ ↪ V := ⟨fun n => bz c x (bi (q n)), hbz_inj.comp fun _ _ h => hq.injective (Subtype.ext (congrArg (fun z : Iio (rk c x) => z.1) h))⟩
  refine ⟨g, k.down, fun m n hmn => ?_⟩
  have hlt : bz c x (bi (q m)) < bz c x (bi (q n)) := (Ordinal.enum_lt_enum (r := ((· < ·) : cl c x → cl c x → Prop))).2 (hq hmn)
  exact (cl_eq c (bz_mem c x _) (cl_of_lt c (bz_mem c x _) (bz_mem c x _) hlt)).trans (congrArg ULift.down (raw (s m)).2)

theorem main : type_of% @Erdos603.erdos_603 := fun C => by
  classical
  let Color := C.out
  let T : Cardinal.{0} := Order.succ (max #Color ℵ₀)
  let X := (Order.succ (T * #(Option Color) ^ T)).ord.ToType
  obtain ⟨hInf, hRam⟩ := ramsey Color
  let E := {e : Finset X // e.card = 2}
  let bg (S : Set X) : Set E := {e | (e.1 : Set X) ⊆ S}
  let A (f : ℕ ↪ X) : Set E := bg (range f)
  let V : Type := ↥(⋃ f, A f)
  let B (f : ℕ ↪ X) : Set V := Subtype.val ⁻¹' A f
  have hBimg (f) : Subtype.val '' B f = A f := by ext e; exact ⟨fun ⟨_, h, he⟩ => he ▸ h, fun h => ⟨⟨e, mem_iUnion.2 ⟨f, h⟩⟩, h, rfl⟩⟩
  refine ⟨V, range B, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨f, rfl⟩
    rw [show #↥(B f) = #↥(A f) by rw [← hBimg f, mk_image_eq Subtype.val_injective]]
    have hcnt : (A f).Countable := by
      let m (p : {p : ℕ × ℕ // p.1 ≠ p.2}) : E := ⟨{f p.1.1, f p.1.2}, Finset.card_pair fun h => p.2 (f.injective h)⟩
      refine (countable_range m).mono fun e he => ?_
      obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.1 e.2
      obtain ⟨a, ha⟩ := he (by rw [heq]; simp : x ∈ e.1); obtain ⟨b, hb⟩ := he (by rw [heq]; simp : y ∈ e.1)
      exact ⟨⟨(a, b), fun h => hxy (ha.symm.trans ((congrArg f h).trans hb))⟩, Subtype.ext (by change {f a, f b} = e.1; rw [ha, hb, heq])⟩
    have hinf : (A f).Infinite := by
      let ci (n : ℕ) : E := ⟨{f (2 * n), f (2 * n + 1)}, Finset.card_pair fun h => by have := f.injective h; omega⟩
      refine infinite_of_injective_forall_mem (f := ci) (fun m n h => ?_) fun n z hz => ?_
      · have hm : f (2 * m) ∈ (ci n).1 := h ▸ (by simp [ci] : f (2 * m) ∈ (ci m).1)
        rcases by simpa [ci] using hm with e | e <;> omega
      · rcases by simpa [ci] using hz with rfl | rfl; exact ⟨2 * n, rfl⟩; exact ⟨2 * n + 1, rfl⟩
    haveI := hcnt.to_subtype; haveI := hinf.to_subtype; exact mk_eq_aleph0 _
  · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ _ hcard
    have hA : #↥(bg (range f ∩ range g)) = 2 := by
      have : bg (range f ∩ range g) = A f ∩ A g := by ext e; exact subset_inter_iff
      rw [this, ← hBimg f, ← hBimg g, ← image_inter Subtype.val_injective, mk_image_eq Subtype.val_injective]; exact hcard
    have hfin : (bg (range f ∩ range g)).Finite := lt_aleph0_iff_set_finite.1 (hA ▸ natCast_lt_aleph0)
    have hnc : (bg (range f ∩ range g)).ncard = 2 := by have := Set.cast_ncard hfin; rw [hA] at this; exact_mod_cast this
    obtain ⟨e₁, e₂, hne, heq⟩ := Set.ncard_eq_two.1 hnc
    have he₁ : e₁ ∈ bg (range f ∩ range g) := heq ▸ by simp
    have he₂ : e₂ ∈ bg (range f ∩ range g) := heq ▸ by simp
    have hns1 : ¬ e₁.1 ⊆ e₂.1 := fun hs => hne (Subtype.ext (Finset.eq_of_subset_of_card_le hs (by rw [e₁.2, e₂.2])))
    have hns2 : ¬ e₂.1 ⊆ e₁.1 := fun hs => hne.symm (Subtype.ext (Finset.eq_of_subset_of_card_le hs (by rw [e₁.2, e₂.2])))
    obtain ⟨x, hx₁, hx₂⟩ := Finset.not_subset.1 hns1; obtain ⟨y, hy₂, hy₁⟩ := Finset.not_subset.1 hns2
    have hxy : x ≠ y := fun h => hx₂ (h ▸ hy₂)
    let d : E := ⟨{x, y}, Finset.card_pair hxy⟩
    have hd : d ∈ bg (range f ∩ range g) := fun z hz => (by simpa [d] using hz : z = x ∨ z = y).elim (fun e => e ▸ he₁ hx₁) (fun e => e ▸ he₂ hy₂)
    rw [heq] at hd
    rcases hd with rfl | rfl
    · exact hy₁ (by simp [d])
    · exact hx₂ (by simp [d])
  · ext v; simp only [mem_sUnion, mem_range, mem_univ, iff_true]; obtain ⟨f, hf⟩ := mem_iUnion.1 v.2; exact ⟨B f, ⟨f, rfl⟩, hf⟩
  · intro col
    let f₀ : ℕ ↪ X := Infinite.natEmbedding _
    let e₀ : E := ⟨{f₀ 0, f₀ 1}, Finset.card_pair fun h => by have := f₀.injective h; omega⟩
    have he₀ : e₀ ∈ ⋃ f, A f := mem_iUnion.2 ⟨f₀, fun z hz => (by simpa [e₀] using hz : z = f₀ 0 ∨ z = f₀ 1).elim (fun h => ⟨0, h.symm⟩) (fun h => ⟨1, h.symm⟩)⟩
    let ec (e : E) : Color := if h : e ∈ ⋃ f, A f then col ⟨e, h⟩ else col ⟨e₀, he₀⟩
    let c (a b : X) : Color := if h : a ≠ b then ec ⟨{a, b}, Finset.card_pair h⟩ else col ⟨e₀, he₀⟩
    obtain ⟨g, k, hg⟩ := hRam c
    refine ⟨B g, ⟨g, rfl⟩, fun u hu v hv => ?_⟩
    have hm (e : V) (he : e ∈ B g) : col e = k := by
      obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.1 e.1.2
      obtain ⟨m, hm⟩ := he (by rw [heq]; simp : x ∈ e.1.1); obtain ⟨n, hn⟩ := he (by rw [heq]; simp : y ∈ e.1.1)
      have hmn : m ≠ n := fun h => hxy (hm.symm.trans ((congrArg g h).trans hn))
      have hgmn : g m ≠ g n := fun h => hmn (g.injective h)
      have hec : col e = ec e.1 := by dsimp [ec]; rw [dif_pos e.2]
      rw [hec]
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have he1 : e.1 = ⟨{g m, g n}, Finset.card_pair hgmn⟩ := Subtype.ext (by change e.1.1 = {g m, g n}; rw [hm, hn, heq])
        rw [he1]; exact (dif_pos hgmn).symm.trans (hg m n hlt)
      · have he1 : e.1 = ⟨{g n, g m}, Finset.card_pair hgmn.symm⟩ := Subtype.ext (by change e.1.1 = {g n, g m}; rw [hm, hn]; simpa [Finset.pair_comm] using heq)
        rw [he1]; exact (dif_pos hgmn.symm).symm.trans (hg n m hgt)
    rw [hm u hu, hm v hv]

end OMA.E603

theorem OMA.solution : type_of% @Erdos603.erdos_603 := OMA.E603.main
