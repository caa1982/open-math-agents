import OMAStatements.S_mo_285301
import Mathlib

open OMA.S_mo_285301

namespace HB285301

open OMA.S_mo_285301 Finset

def adj {n : ℕ} (t : ℕ) (G : Fin n → Finset (Fin n)) : Output t G → Output t G → Prop
  | .inl (i, v), .inl (j, u) => j = i ∧ u ∈ G v
  | .inl (_, v), .inr (h, c) => h.1 = v ∧ c = Cell.socket
  | .inr (h, c), .inl (_, v) => c = Cell.socket ∧ v = h.1
  | .inr (h, c), .inr (h', c') => h' = h ∧ c' ∈ inside t c

lemma mem_nb {n : ℕ} (t : ℕ) (G : Fin n → Finset (Fin n)) (x y : Output t G) :
    y ∈ neighbors t G x ↔ adj t G x y := by
  rcases x with ⟨i, v⟩ | ⟨h, c⟩ <;> rcases y with ⟨j, u⟩ | ⟨⟨w, k⟩, c'⟩
  · simp [neighbors, adj]
    tauto
  · simp only [neighbors, adj, Finset.inr_mem_disjSum, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.mk.injEq]
    constructor
    · rintro ⟨j, hj, rfl⟩
      cases hj
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨k, rfl, rfl⟩
  · by_cases hc : c = Cell.socket
    · subst hc
      simp [neighbors, adj]
      tauto
    · simp [neighbors, adj, hc]
  · simp [neighbors, adj]
    tauto

lemma inside_irrefl (t : ℕ) (c : Cell t) : c ∉ inside t c := by
  cases c <;> simp [inside]

lemma inside_symm (t : ℕ) (c c' : Cell t) : c' ∈ inside t c ↔ c ∈ inside t c' := by
  cases c <;> cases c' <;> simp [inside]

lemma inside_tf (t : ℕ) (c c1 c2 : Cell t) (h1 : c1 ∈ inside t c) (h2 : c2 ∈ inside t c) :
    c2 ∉ inside t c1 := by
  cases c <;> cases c1 <;> cases c2 <;> simp_all [inside]

lemma tf {n : ℕ} (t : ℕ) (G : Fin n → Finset (Fin n)) (hG : SimpleTriangleFree G) :
    SimpleTriangleFree (neighbors t G) := by
  obtain ⟨h1, h2, h3⟩ := hG
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [mem_nb]
    rcases x with ⟨i, v⟩ | ⟨h, c⟩
    · simp [adj, h1]
    · simp [adj, inside_irrefl]
  · intro x y
    rw [mem_nb, mem_nb]
    rcases x with ⟨i, v⟩ | ⟨h, c⟩ <;> rcases y with ⟨j, u⟩ | ⟨h', c'⟩
    · simp only [adj]
      rw [h2 v u]
      constructor <;> rintro ⟨rfl, hh⟩ <;> exact ⟨rfl, hh⟩
    · simp only [adj]
      constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
    · simp only [adj]
      constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
    · simp only [adj]
      rw [inside_symm]
      constructor <;> rintro ⟨rfl, hh⟩ <;> exact ⟨rfl, hh⟩
  · intro x y hy z hz
    rw [mem_nb] at hy hz ⊢
    rcases x with ⟨i, v⟩ | ⟨h, c⟩ <;> rcases y with ⟨j, u⟩ | ⟨h', c'⟩ <;>
      rcases z with ⟨k, w⟩ | ⟨h'', c''⟩ <;> simp only [adj] at hy hz ⊢
    · exact fun hh => h3 v u hy.2 w hz.2 hh.2
    · rintro ⟨rfl, -⟩
      exact h1 _ (hz.1 ▸ hy.2)
    · rintro ⟨-, rfl⟩
      exact h1 _ (hy.1 ▸ hz.2)
    · rintro ⟨-, hh⟩
      rw [hy.2, hz.2] at hh
      exact inside_irrefl t _ hh
    · rintro ⟨-, hh⟩
      rw [hy.2, hz.2] at hh
      exact h1 _ hh
    · rintro ⟨-, rfl⟩
      rw [hy.1] at hz
      exact inside_irrefl t _ hz.2
    · rintro ⟨rfl, -⟩
      rw [hz.1] at hy
      exact inside_irrefl t _ hy.2
    · rintro ⟨-, hh⟩
      exact inside_tf t c c' c'' hy.2 hz.2 hh

lemma card_inside (t : ℕ) (c : Cell t) (hc : c ≠ Cell.socket) : (inside t c).card = t + 3 := by
  cases c with
  | left i =>
    simp only [inside]
    rw [card_insert_of_notMem (by simp), card_image_of_injective _ (fun a b h => by cases h; rfl)]
    simp
  | right i =>
    simp only [inside]
    rw [card_insert_of_notMem (by simp), card_image_of_injective _ (fun a b h => by cases h; rfl)]
    simp
  | leftTip =>
    simp only [inside]
    rw [card_insert_of_notMem (by simp), card_image_of_injective _ (fun a b h => by cases h; rfl)]
    simp
  | rightTip =>
    simp only [inside]
    rw [card_insert_of_notMem (by simp), card_image_of_injective _ (fun a b h => by cases h; rfl)]
    simp
  | socket => exact absurd rfl hc

lemma deg {n : ℕ} (t : ℕ) (G : Fin n → Finset (Fin n)) (h3 : ∀ v, (G v).card ≤ 3)
    (x : Output t G) : (neighbors t G x).card = t + 3 := by
  rcases x with ⟨i, v⟩ | ⟨h, c⟩
  · simp only [neighbors]
    rw [card_disjSum, card_image_of_injective _ (fun a b h => by cases h; rfl),
      card_image_of_injective _ (fun a b h => by cases h; rfl)]
    simp only [card_univ, Fintype.card_fin]
    have := h3 v
    omega
  · simp only [neighbors]
    rw [card_disjSum, card_image_of_injective _ (fun a b h => by cases h; rfl)]
    by_cases hc : c = Cell.socket
    · subst hc
      rw [if_pos rfl, card_image_of_injective _ (fun a b h => by cases h; rfl)]
      simp [inside]
    · rw [if_neg hc, card_inside t c hc]
      simp

def cellEquiv (t : ℕ) : Cell t ≃ Option (Option (Option (Fin (t+2) ⊕ Fin (t+2)))) where
  toFun
    | .left i => some (some (some (Sum.inl i)))
    | .right i => some (some (some (Sum.inr i)))
    | .leftTip => some (some none)
    | .rightTip => some none
    | .socket => none
  invFun
    | some (some (some (Sum.inl i))) => .left i
    | some (some (some (Sum.inr i))) => .right i
    | some (some none) => .leftTip
    | some none => .rightTip
    | none => .socket
  left_inv c := by cases c <;> rfl
  right_inv o := by
    rcases o with _ | _ | _ | i | i <;> rfl

lemma card_cell (t : ℕ) : Fintype.card (Cell t) = 2 * (t + 3) + 1 := by
  rw [Fintype.card_congr (cellEquiv t)]
  simp
  omega

lemma card_fibers {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β] (s : Finset (α × β))
    (k : ℕ) (h : ∀ i, ((s.filter (fun p => p.1 = i)).image Prod.snd).card ≤ k) :
    s.card ≤ Fintype.card α * k := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (by simp)]
  calc ∑ i, (s.filter (fun p => p.1 = i)).card ≤ ∑ _i : α, k := by
        refine sum_le_sum (fun i _ => ?_)
        rw [← card_image_of_injOn (f := Prod.snd)]
        · exact h i
        · intro p hp q hq hpq
          simp only [coe_filter, Set.mem_setOf_eq] at hp hq
          exact Prod.ext (hp.2.trans hq.2.symm) hpq
    _ = Fintype.card α * k := by simp

lemma gadget_bound (t : ℕ) (T : Finset (Cell t)) (hT : ∀ x ∈ T, ∀ y ∈ T, y ∉ inside t x) :
    T.card ≤ t + 3 := by
  have hL : (univ.image (Cell.left (t := t))).card = t + 2 := by
    rw [card_image_of_injective _ (fun a b h => by cases h; rfl)]; simp
  have hR : (univ.image (Cell.right (t := t))).card = t + 2 := by
    rw [card_image_of_injective _ (fun a b h => by cases h; rfl)]; simp
  by_cases hl : ∃ i, Cell.left i ∈ T
  · obtain ⟨i, hi⟩ := hl
    by_cases hs : Cell.socket ∈ T
    · have hsub : T ⊆ insert Cell.socket (univ.image Cell.left) := by
        intro c hc
        cases c with
        | left j => simp
        | right j => exact absurd hc (fun hc => hT _ hi _ hc (by simp [inside]))
        | leftTip => exact absurd hc (fun hc => hT _ hs _ hc (by simp [inside]))
        | rightTip => exact absurd hc (fun hc => hT _ hi _ hc (by simp [inside]))
        | socket => simp
      calc T.card ≤ _ := card_le_card hsub
        _ ≤ _ := card_insert_le _ _
        _ = t + 3 := by rw [hL]
    · have hsub : T ⊆ insert Cell.leftTip (univ.image Cell.left) := by
        intro c hc
        cases c with
        | left j => simp
        | right j => exact absurd hc (fun hc => hT _ hi _ hc (by simp [inside]))
        | leftTip => simp
        | rightTip => exact absurd hc (fun hc => hT _ hi _ hc (by simp [inside]))
        | socket => exact absurd hc hs
      calc T.card ≤ _ := card_le_card hsub
        _ ≤ _ := card_insert_le _ _
        _ = t + 3 := by rw [hL]
  · by_cases hr : ∃ i, Cell.right i ∈ T
    · obtain ⟨i, hi⟩ := hr
      by_cases hs : Cell.socket ∈ T
      · have hsub : T ⊆ insert Cell.socket (univ.image Cell.right) := by
          intro c hc
          cases c with
          | left j => exact absurd hc (fun hc => hT _ hi _ hc (by simp [inside]))
          | right j => simp
          | leftTip => exact absurd hc (fun hc => hT _ hi _ hc (by simp [inside]))
          | rightTip => exact absurd hc (fun hc => hT _ hs _ hc (by simp [inside]))
          | socket => simp
        calc T.card ≤ _ := card_le_card hsub
          _ ≤ _ := card_insert_le _ _
          _ = t + 3 := by rw [hR]
      · have hsub : T ⊆ insert Cell.rightTip (univ.image Cell.right) := by
          intro c hc
          cases c with
          | left j => exact absurd hc (fun hc => hT _ hi _ hc (by simp [inside]))
          | right j => simp
          | leftTip => exact absurd hc (fun hc => hT _ hi _ hc (by simp [inside]))
          | rightTip => simp
          | socket => exact absurd hc hs
        calc T.card ≤ _ := card_le_card hsub
          _ ≤ _ := card_insert_le _ _
          _ = t + 3 := by rw [hR]
    · have hsub : T ⊆ {Cell.leftTip, Cell.rightTip, Cell.socket} := by
        intro c hc
        cases c with
        | left j => exact absurd ⟨j, hc⟩ hl
        | right j => exact absurd ⟨j, hc⟩ hr
        | leftTip => simp
        | rightTip => simp
        | socket => simp
      calc T.card ≤ _ := card_le_card hsub
        _ ≤ 3 := card_le_three
        _ ≤ t + 3 := by omega

lemma upper {n : ℕ} (t a : ℕ) (G : Fin n → Finset (Fin n)) (ha : IsIndependenceNumber G a)
    (s : Finset (Output t G)) (hs : Independent (neighbors t G) s) :
    s.card ≤ (t + 1) * a + Fintype.card (Hole t G) * (t + 3) := by
  rw [← card_toLeft_add_card_toRight (u := s)]
  apply add_le_add
  · have := card_fibers s.toLeft a (fun i => by
      apply ha.2
      intro x hx y hy hxy
      simp only [mem_image, mem_filter, mem_toLeft] at hx hy
      obtain ⟨⟨i1, x1⟩, ⟨hx1, rfl⟩, rfl⟩ := hx
      obtain ⟨⟨i2, y1⟩, ⟨hy1, rfl⟩, rfl⟩ := hy
      exact hs _ hx1 _ hy1 ((mem_nb _ _ _ _).2 ⟨rfl, hxy⟩))
    simpa using this
  · apply card_fibers
    intro h
    apply gadget_bound
    intro x hx y hy hxy
    simp only [mem_image, mem_filter, mem_toRight] at hx hy
    obtain ⟨⟨h1, x1⟩, ⟨hx1, rfl⟩, rfl⟩ := hx
    obtain ⟨⟨h2, y1⟩, ⟨hy1, rfl⟩, rfl⟩ := hy
    exact hs _ hx1 _ hy1 ((mem_nb _ _ _ _).2 ⟨rfl, hxy⟩)

lemma lower {n : ℕ} (t a : ℕ) (G : Fin n → Finset (Fin n)) (ha : IsIndependenceNumber G a) :
    ∃ s : Finset (Output t G), Independent (neighbors t G) s ∧
      s.card = (t + 1) * a + Fintype.card (Hole t G) * (t + 3) := by
  obtain ⟨S, hS, hSc⟩ := ha.1
  set L : Finset (Cell t) := insert Cell.leftTip (univ.image Cell.left) with hLdef
  have hL : L.card = t + 3 := by
    rw [hLdef, card_insert_of_notMem (by simp),
      card_image_of_injective _ (fun a b h => by cases h; rfl)]
    simp
  refine ⟨(univ ×ˢ S).disjSum (univ ×ˢ L), ?_, ?_⟩
  · intro x hx y hy hxy
    rw [mem_nb] at hxy
    rcases x with ⟨i, v⟩ | ⟨h, c⟩ <;> rcases y with ⟨j, u⟩ | ⟨h', c'⟩ <;>
      simp only [inl_mem_disjSum, inr_mem_disjSum, mem_product, mem_univ, true_and] at hx hy <;>
      simp only [adj] at hxy
    · exact hS _ hx _ hy hxy.2
    · rw [hxy.2] at hy; simp [hLdef] at hy
    · rw [hxy.1] at hx; simp [hLdef] at hx
    · rw [hLdef] at hx hy
      simp only [mem_insert, mem_image, mem_univ, true_and] at hx hy
      rcases hx with rfl | ⟨i, rfl⟩ <;> rcases hy with rfl | ⟨j, rfl⟩ <;> simp [inside] at hxy
  · rw [card_disjSum, card_product, card_product, hL, hSc]
    simp

end HB285301

open HB285301 in
theorem OMA.solution : type_of% @OMA.S_mo_285301.main := by
  intro n t a G hG h3 ha
  refine ⟨tf t G hG, deg t G h3, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, card_cell]
    simp
  · obtain ⟨s, hs, hsc⟩ := lower t a G ha
    exact ⟨⟨s, hs, hsc⟩, fun s hs => upper t a G ha s hs⟩
