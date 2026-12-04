import FormalConjectures.ErdosProblems.«1168»
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Cardinal.Pigeonhole

open Cardinal Ordinal Set
open scoped Cardinal
noncomputable section

namespace OMA.E1168

private lemma union_le {α ι : Type} {κ μ : Cardinal} (A : ι → Set α) (hι : #ι ≤ κ) (hA : ∀ i, #(A i) ≤ μ) :
    #(⋃ i, A i) ≤ κ * μ := (Cardinal.mk_iUnion_le A).trans (mul_le_mul' hι (ciSup_le' hA))

private lemma exists_outside {α : Type} {μ : Cardinal} (R S : Set α) (hS : #S ≤ μ) (hR : μ < #R) : (R \ S).Nonempty := by
  by_contra h; exact hR.not_ge ((Cardinal.mk_le_mk_of_subset fun x hx => by by_contra hx'; exact h ⟨x, hx, hx'⟩).trans hS)

private lemma exists_free_transversal {α ι : Type} {μ : Cardinal} (hμ : ℵ₀ ≤ μ) (hι : #ι ≤ μ)
    (f : α → Set α) (hf : ∀ x, #(f x) ≤ μ) (A : ι → Set α) (hA : ∀ i, Order.succ μ < #(A i)) :
    ∃ B : Set α, #B ≤ μ ∧ (∀ i, (B ∩ A i).Nonempty) ∧ (∀ x ∈ B, ∀ y ∈ B, x ≠ y → y ∉ f x) := by
  classical
  let step (S : Set α) : Set α := S ∪ ⋃ x ∈ S, f x
  let clos (S : Set α) : Set α := ⋃ n : ℕ, step^[n] S
  have hcl_sub (S : Set α) : S ⊆ clos S := fun _ hx => mem_iUnion.2 ⟨0, hx⟩
  have hcl_cl (S : Set α) : ∀ x ∈ clos S, f x ⊆ clos S := fun x hx y hy =>
    let ⟨n, hn⟩ := mem_iUnion.1 hx
    mem_iUnion.2 ⟨n + 1, by rw [Function.iterate_succ_apply']; exact Or.inr (mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨hn, hy⟩⟩)⟩
  have hcl_card (S : Set α) (hS : #S ≤ μ) : #(clos S) ≤ μ := (union_le _ (by simpa using hμ) fun n => by
    induction n with
    | zero => exact hS
    | succ n ih =>
      rw [Function.iterate_succ_apply']; refine (mk_union_le _ _).trans ?_
      have h' : #(⋃ x ∈ step^[n] S, f x) ≤ μ := by rw [biUnion_eq_iUnion]; exact (union_le _ ih fun x => hf x.1).trans_eq (mul_eq_self hμ)
      exact (add_le_add ih h').trans_eq (by rw [add_eq_max hμ, max_self])).trans_eq (mul_eq_self hμ)
  let X := (Order.succ (Order.succ μ)).ord.ToType
  let Small := {S : Set α // #S ≤ μ ∧ ∀ x ∈ S, f x ⊆ S}
  let old (i : X) (p : ∀ j, j < i → Small) : Set α := ⋃ j : Iio i, (p j.1 j.2).1
  have hOld (i : X) (p : ∀ j, j < i → Small) : #(old i p) ≤ Order.succ μ := by
    have hi : #(Iio i) ≤ Order.succ μ := Order.le_of_lt_succ (by simpa [X] using mk_Iio_lt i (by simp [X]))
    exact (union_le _ hi fun j => (p j.1 j.2).2.1).trans ((mul_le_mul' le_rfl (Order.le_succ μ)).trans_eq (mul_eq_self (hμ.trans (Order.le_succ μ))))
  let pt (i : X) (p : ∀ j, j < i → Small) (k : ι) : α := (exists_outside (A k) (old i p) (hOld i p) (hA k)).choose
  let build (i : X) (p : ∀ j, j < i → Small) : Small := ⟨clos (range (pt i p)), hcl_card _ (mk_range_le.trans hι), hcl_cl _⟩
  let seq : X → Small := wellFounded_lt.fix build
  have hseq (i : X) : seq i = build i (fun j _ => seq j) := WellFounded.fix_eq _ _ _
  let L (i : X) : Set α := (seq i).1 \ old i (fun j _ => seq j)
  have hIncl {i j : X} (hij : i < j) : (seq i).1 ⊆ old j (fun k _ => seq k) := fun _ hx => mem_iUnion.2 ⟨⟨i, hij⟩, hx⟩
  have hDisj {i j : X} (hij : i ≠ j) : Disjoint (L i) (L j) := (lt_or_gt_of_ne hij).elim
    (fun h => disjoint_left.2 fun _ hxi hxj => hxj.2 (hIncl h hxi.1))
    (fun h => (disjoint_left.2 fun _ hxj hxi => hxi.2 (hIncl h hxj.1)).symm)
  have hMeet (j : X) (i : ι) : (L j ∩ A i).Nonempty := by
    let p : ∀ k, k < j → Small := fun k _ => seq k
    have hp := (exists_outside (A i) (old j p) (hOld j p) (hA i)).choose_spec
    exact ⟨pt j p i, ⟨by rw [hseq]; exact hcl_sub _ (mem_range_self i), hp.2⟩, hp.1⟩
  let S (i : X) := ⋃ x ∈ L i, f x
  have hS (i : X) : #(S i) ≤ μ := by
    unfold S; rw [biUnion_eq_iUnion]
    exact (union_le _ ((mk_le_mk_of_subset sdiff_subset).trans (seq i).2.1) fun x => hf x.1).trans_eq (mul_eq_self hμ)
  let N (i : X) : Set X := {j | (L j ∩ S i).Nonempty}
  have hN (i : X) : #(N i) ≤ μ := by
    let w (j : N i) : S i := ⟨j.2.choose, j.2.choose_spec.2⟩
    refine (mk_le_of_injective (f := w) fun j k he => Subtype.ext <| by
      by_contra hn; exact disjoint_left.1 (hDisj hn) j.2.choose_spec.1 ((show k.2.choose = j.2.choose from (congrArg Subtype.val he).symm) ▸ k.2.choose_spec.1)).trans (hS i)
  let C := (Order.succ μ).ord.ToType
  let forb (x : X) (prev : ∀ y, y < x → C) : Set C := range fun y : {y // y < x ∧ y ∈ N x} => prev y.1 y.2.1
  have hforb (x : X) (prev : ∀ y, y < x → C) : #(forb x prev) ≤ μ := mk_range_le.trans ((mk_le_mk_of_subset fun _ hx => hx.2).trans (hN x))
  let sel (x : X) (prev : ∀ y, y < x → C) : C := (exists_outside univ (forb x prev) (hforb x prev) (by simp [C])).choose
  let c : X → C := wellFounded_lt.fix sel
  have hc : ∀ x y, y < x → y ∈ N x → c x ≠ c y := fun x y hlt hy he => by
    have hcx : c x = sel x (fun y _ => c y) := WellFounded.fix_eq _ _ _
    exact (exists_outside univ (forb x (fun y _ => c y)) (hforb x (fun y _ => c y)) (by simp [C])).choose_spec.2 ⟨⟨y, hlt, hy⟩, (hcx ▸ he).symm⟩
  obtain ⟨q, hq⟩ := infinite_pigeonhole_card_lt c (by simp [C, X] : #C < #X) (by simpa [X] using hμ.trans ((Order.le_succ μ).trans (Order.le_succ _)))
  let e : ι ↪ (c ⁻¹' {q}) := Classical.choice ((Cardinal.le_def _ _).1 (hι.trans ((Order.le_succ μ).trans (by simpa [C] using hq.le))))
  let point (i : ι) : α := (hMeet (e i).1 i).choose
  have hp (i : ι) : point i ∈ L (e i).1 ∧ point i ∈ A i := (hMeet (e i).1 i).choose_spec
  refine ⟨range point, mk_range_le.trans hι, fun i => ⟨point i, mem_range_self i, (hp i).2⟩, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hn h
  have hij : (e i).1 ≠ (e j).1 := fun he => hn (congrArg point (e.injective (Subtype.ext he)))
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (hp j).1.2 (hIncl hlt ((seq (e i).1).2.2 _ (hp i).1.1 h))
  · exact hc _ _ hgt ⟨point j, (hp j).1, mem_iUnion.2 ⟨point i, mem_iUnion.2 ⟨(hp i).1, h⟩⟩⟩ ((e i).2.trans (e j).2.symm)

private abbrev baseCard : Cardinal.{0} := ℵ_ ω
private abbrev targetCard : Cardinal.{0} := Order.succ baseCard
private abbrev Vertices := targetCard.ord.ToType
private abbrev Requirement := {S : Set Vertices // #S = baseCard}
private def layerCard (n : ℕ) : Cardinal.{0} := ℵ_ (n : Ordinal)
private lemma base_inf : ℵ₀ ≤ baseCard := aleph0_le_aleph _
private lemma vert_card : #Vertices = targetCard := by rw [mk_toType, card_ord]

private lemma negative (hGCH : GCH) : ¬ CardinalCountableColorRamsey targetCard := by
  classical
  have henum : Nonempty (Requirement ↪ Vertices) := by
    let e (S : Requirement) : baseCard.out ≃ S.1 := (Cardinal.eq.1 (by rw [mk_out, S.2])).some
    let f (S : Requirement) (x : baseCard.out) : Vertices := (e S x).1
    have hr (S : Requirement) : range (f S) = S.1 := by
      ext x; exact ⟨fun ⟨a, ha⟩ => ha ▸ (e S a).2, fun hx => let ⟨a, ha⟩ := (e S).surjective ⟨x, hx⟩; ⟨a, congrArg Subtype.val ha⟩⟩
    have hpow : (2 : Cardinal) ^ baseCard = targetCard := by
      change (2 : Cardinal.{0}) ^ ℵ_ (ω : Ordinal.{0}) = Order.succ (ℵ_ (ω : Ordinal.{0}))
      rw [succ_aleph, ← Order.succ_eq_add_one]; exact hGCH ω
    have hfCard : #(baseCard.out → Vertices) = targetCard := by
      rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_out, vert_card, ← hpow, ← power_mul, mul_eq_self base_inf]
    exact (Cardinal.le_def _ _).1 ((mk_le_of_injective (f := f) fun S T h => Subtype.ext (by rw [← hr S, ← hr T, h])).trans_eq (hfCard.trans vert_card.symm))
  obtain ⟨index⟩ := henum
  let Elig (b : Vertices) := {S : Requirement // index S < b ∧ S.1 ⊆ Iio b}
  have helig (b : Vertices) : #(Elig b) ≤ baseCard :=
    (mk_le_of_injective (f := fun S : Elig b => (⟨index S.1, S.2.1⟩ : Iio b)) fun _ _ h => Subtype.ext (index.injective (congrArg Subtype.val h))).trans
      (Order.lt_succ_iff.1 (by have h := mk_Iio_lt b (by rw [vert_card, type_toType]); rwa [vert_card] at h))
  let enumE (b : Vertices) : Elig b ↪ baseCard.ord.ToType := ((Cardinal.le_def _ _).1 (by rw [mk_toType, card_ord]; exact helig b)).some
  let I (b : Vertices) (n : ℕ) := {S : Elig b // ((enumE b S).toOrd : Ordinal) < (layerCard n).ord}
  let A (b : Vertices) (n : ℕ) (S : I b n) : Set Vertices := S.1.1.1
  have hbuck (b : Vertices) (n : ℕ) : #(I b n) ≤ layerCard n := by
    let f (i : I b n) : (layerCard n).ord.ToType := Ordinal.ToType.mk ⟨(enumE b i.1).toOrd, i.2⟩
    simpa only [mk_toType, card_ord] using mk_le_of_injective (f := f) fun _ _ h =>
      Subtype.ext ((enumE b).injective (Ordinal.ToType.mk.symm.injective (Subtype.ext (congrArg (fun t : Iio (layerCard n).ord => (t : Ordinal)) ((Ordinal.ToType.mk (o := (layerCard n).ord)).injective h)))))
  have hStep (b : Vertices) (n : ℕ) (f : Vertices → Set Vertices) (hf : ∀ x, #(f x) ≤ layerCard n) :
      ∃ B : Set Vertices, #B ≤ layerCard n ∧ (∀ i, (B ∩ A b n i).Nonempty) ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → y ∉ f x :=
    exists_free_transversal (aleph0_le_aleph _) (hbuck b n) f hf (A b n) fun S =>
      S.1.1.2 ▸ (by change Order.succ (ℵ_ (n : Ordinal)) < ℵ_ ω; rw [succ_aleph, aleph_lt_aleph, ← Nat.cast_add_one]; exact Ordinal.natCast_lt_omega0 _)
  let Row (b : Vertices) := (n : ℕ) → {B : Set Vertices // #B ≤ layerCard n ∧ B ⊆ Iio b}
  let pred (b : Vertices) (rows : ∀ x, x < b → Row x) (n : ℕ) (x : Vertices) : Set Vertices := if h : x < b then (rows x h n).1 else ∅
  have hp (b : Vertices) (prev : ∀ x, x < b → Row x) (n : ℕ) (x : Vertices) : #(pred b prev n x) ≤ layerCard n := by
    dsimp [pred]; split; exact (prev x ‹x < b› n).2.1; simp
  let B (b : Vertices) (prev : ∀ x, x < b → Row x) (n : ℕ) := (hStep b n (pred b prev n) (hp b prev n)).choose
  have hB (b : Vertices) (prev : ∀ x, x < b → Row x) (n : ℕ) := (hStep b n (pred b prev n) (hp b prev n)).choose_spec
  let F (b : Vertices) (prev : ∀ x, x < b → Row x) : Row b := fun n => ⟨B b prev n ∩ Iio b, (mk_le_mk_of_subset inter_subset_left).trans (hB b prev n).1, inter_subset_right⟩
  let rows (b : Vertices) : Row b := wellFounded_lt.fix F b
  have hFix (b : Vertices) : rows b = F b (fun x _ => rows x) := WellFounded.fix_eq wellFounded_lt F b
  let R (b : Vertices) (n : ℕ) : Set Vertices := (rows b n).1
  have hhit (b : Vertices) (n : ℕ) (i : I b n) : (R b n ∩ A b n i).Nonempty := by
    change ((rows b n).1 ∩ A b n i).Nonempty; rw [hFix]
    obtain ⟨x, hx, hxi⟩ := (hB b (fun x _ => rows x) n).2.1 i; exact ⟨x, ⟨hx, i.1.2.2 hxi⟩, hxi⟩
  have hfree (b : Vertices) (n : ℕ) (x : Vertices) (hx : x ∈ R b n) (y : Vertices) (hy : y ∈ R b n) (hxy : x ≠ y) : y ∉ R x n := by
    change x ∈ (rows b n).1 at hx; change y ∈ (rows b n).1 at hy; rw [hFix] at hx hy
    have h := (hB b (fun x _ => rows x) n).2.2 x hx.1 y hy.1 hxy
    rwa [show pred b (fun x _ => rows x) n x = R x n by dsimp [pred]; rw [if_pos (Set.mem_Iio.1 hx.2)]] at h
  let ev (x y : Vertices) : ℕ := if h : ∃ n, x ∈ R y n then Nat.find h + 1 else 0
  let col : Sym2 Vertices → ℕ := Sym2.lift ⟨fun x y => ev (min x y) (max x y), fun x y => by change ev (min x y) (max x y) = ev (min y x) (max y x); rw [min_comm, max_comm]⟩
  have hcomm (x y : Vertices) : col s(x, y) = col s(y, x) := by change ev (min x y) (max x y) = ev (min y x) (max y x); rw [min_comm, max_comm]
  have hmem {x y : Vertices} (hxy : x < y) {n : ℕ} (h : col s(x, y) = n + 1) : x ∈ R y n := by
    change ev (min x y) (max x y) = n + 1 at h; rw [min_eq_left hxy.le, max_eq_right hxy.le] at h; dsimp [ev] at h
    split at h
    · exact (by omega : Nat.find ‹∃ j, x ∈ R y j› = n) ▸ Nat.find_spec ‹∃ j, x ∈ R y j›
    · omega
  have hst {x y z : Vertices} {n : ℕ} (hxy : x < y) (hyz : y < z) (h₁ : col s(x, y) = n + 1) (h₂ : col s(x, z) = n + 1) (h₃ : col s(y, z) = n + 1) : False :=
    hfree z n y (hmem hyz h₃) x (hmem (hxy.trans hyz) h₂) hxy.ne' (hmem hxy h₁)
  intro h; obtain ⟨X, hX, hCard⟩ | ⟨n, x, y, z, hxy, hxz, hyz, h₁, h₂, h₃⟩ := h col
  · obtain ⟨e⟩ := (Cardinal.le_def baseCard.out X).1 (by rw [mk_out, hCard]; exact (Order.lt_succ _).le)
    let f (x : baseCard.out) : Vertices := (e x).1
    let S : Requirement := ⟨range f, (mk_range_eq f fun _ _ he => e.injective (Subtype.ext he)).trans (mk_out _)⟩
    have hSub : S.1 ⊆ X := by rintro _ ⟨a, rfl⟩; exact (e a).2
    let g (s : S.1) : Ordinal := s.1.toOrd
    have hsup : (⨆ j, g j) < targetCard.ord := Ordinal.iSup_lt_of_lt_cof (by rw [(isRegular_succ base_inf).cof_ord, S.2]; exact Order.lt_succ _) fun j => j.1.toOrd.2
    let z : Vertices := Ordinal.ToType.mk ⟨⨆ j, g j, hsup⟩
    have hz (x : Vertices) (hx : x ∈ S.1) : x ≤ z := Ordinal.ToType.mk.symm.le_iff_le.1 (by dsimp [z]; rw [OrderIso.symm_apply_apply]; exact Ordinal.le_iSup g ⟨x, hx⟩)
    let t := max (index S) z
    have ht : #(Iic t) < targetCard := by have h := mk_Iic_lt t (by rw [vert_card, type_toType]) (by rw [vert_card]; exact base_inf.trans (Order.lt_succ _).le); rwa [vert_card] at h
    obtain ⟨b, hb, htb⟩ : ∃ b ∈ X, t < b := by by_contra! hn; exact (not_le_of_gt ht) (hCard.ge.trans (mk_le_mk_of_subset (show X ⊆ Iic t from fun b hb => hn b hb)))
    let S' : Elig b := ⟨S, (le_max_left _ _).trans_lt htb, fun x hx => ((hz x hx).trans (le_max_right _ _)).trans_lt htb⟩
    obtain ⟨o, ho⟩ := exists_lt_of_lt_ciSup' ((lt_ord.1 (Set.mem_Iio.1 (enumE b S').toOrd.2)).trans_le (aleph_limit Ordinal.isSuccLimit_omega0).le)
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 o.2
    obtain ⟨x, hx, hxi⟩ := hhit b n ⟨S', lt_ord.2 (by simpa only [layerCard, ← hn] using ho)⟩
    have hxb : x < b := (rows b n).2.2 hx
    have hpos : 0 < col s(x, b) := by change 0 < ev (min x b) (max x b); rw [min_eq_left hxb.le, max_eq_right hxb.le]; simp [ev, (⟨n, hx⟩ : ∃ m, x ∈ R b m)]
    exact (Nat.ne_of_gt hpos) (hX x (hSub hxi) b hb hxb.ne)
  · have h₁' := (hcomm y x).trans h₁; have h₂' := (hcomm z x).trans h₂; have h₃' := (hcomm z y).trans h₃
    rcases lt_or_gt_of_ne hxy with hxy | hyx
    · rcases lt_or_gt_of_ne hyz with hyz | hzy
      · exact hst hxy hyz h₁ h₂ h₃
      · rcases lt_or_gt_of_ne hxz with hxz | hzx; exact hst hxz hzy h₂ h₁ h₃'; exact hst hzx hxy h₂' h₃' h₁
    · rcases lt_or_gt_of_ne hxz with hxz | hzx
      · exact hst hyx hxz h₁' h₃ h₂
      · rcases lt_or_gt_of_ne hyz with hyz | hzy; exact hst hyz hzx h₃ h₁' h₂'; exact hst hzy hyx h₃' h₂' h₁'

universe u
private lemma negative_lift {c : Cardinal.{0}} (h : ¬ CardinalCountableColorRamsey c) : ¬ CardinalCountableColorRamsey (Cardinal.lift.{u} c) := by
  let C := Cardinal.lift.{u} c
  let e : C.ord.ToType ≃ c.ord.ToType := (lift_mk_eq'.1 (by simp only [mk_ord_toType, Cardinal.lift_uzero, C])).some
  intro hLarge; apply h; intro col
  rcases hLarge (col ∘ Sym2.map e) with ⟨X, hX, hCard⟩ | ⟨n, x, y, z, hxy, hxz, hyz, h₁, h₂, h₃⟩
  · exact Or.inl ⟨e '' X, by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hn; exact hX x hx y hy fun hxy => hn (congrArg e hxy),
      lift_injective (by simpa only [hCard, Cardinal.lift_uzero, C] using mk_image_eq_lift e X e.injective)⟩
  · exact Or.inr ⟨n, e x, e y, e z, fun he => hxy (e.injective he), fun he => hxz (e.injective he), fun he => hyz (e.injective he), h₁, h₂, h₃⟩

end OMA.E1168

open Cardinal Ordinal in
theorem OMA.solution : type_of% @Erdos1168.erdos_1168.variants.under_GCH := fun hGCH => by
  rw [← succ_aleph]
  simpa only [OMA.E1168.targetCard, OMA.E1168.baseCard, Cardinal.lift_succ, lift_aleph, Ordinal.lift_omega0] using OMA.E1168.negative_lift (OMA.E1168.negative hGCH)
