import OMAStatements.S_mo_290942
import Mathlib

open OMA.S_mo_290942

universe u

open CategoryTheory MonoidalCategory Simplicial

/- Proof. A map h from the prism to the standard simplex is determined by its values on vertices,
because a simplex of a standard simplex is determined by its vertices and every vertex of the
prism lies on one of the two ends. On the 0 end h is the coface j, on the 1 end the coface i.
(1) In the asked direction the edge from (i, 0) to (i, 1) would go from i + 1 down to i: impossible.
(2) In the other direction the vertex map (a, 0) to j.succAbove a, (a, 1) to i.succAbove a is
monotone (i < j), so it defines h, and h is unique by the vertex argument.
(3) A k-simplex y of the target lifts: send the entries at most i to the 0 end (unchanged) and the
entries above i to the 1 end (shifted down by one); this lift is monotone and maps to y. -/

section

variable {m : ℕ}

lemma hv_vert {X : SSet.{u}} {N : ℕ} (h : X ⟶ Δ[N]) {n : ℕ} (z : X _⦋n⦌) (k : Fin (n + 1)) :
    h.app _ z k = h.app _ (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op z) 0 := by
  rw [NatTrans.naturality_apply]
  rfl

lemma hv_end0 (h : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 1]) (j : Fin (m + 2))
    (h0 : SSet.ι₀ ≫ h = SSet.stdSimplex.δ j) {n : ℕ} (z : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋n⦌)
    (k : Fin (n + 1)) (hk : z.2 k = 0) : h.app _ z k = j.succAbove (z.1 k) := by
  rw [hv_vert]
  have e : (Δ[m] ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op z =
      SSet.ι₀.app _ (Δ[m].map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op z.1) := by
    refine Prod.ext rfl ?_
    apply SSet.stdSimplex.obj₀Equiv.injective
    exact hk
  rw [e, ← FunctorToTypes.comp, h0]
  rfl

lemma hv_end1 (h : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 1]) (i : Fin (m + 2))
    (h1 : SSet.ι₁ ≫ h = SSet.stdSimplex.δ i) {n : ℕ} (z : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋n⦌)
    (k : Fin (n + 1)) (hk : z.2 k = 1) : h.app _ z k = i.succAbove (z.1 k) := by
  rw [hv_vert]
  have e : (Δ[m] ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op z =
      SSet.ι₁.app _ (Δ[m].map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op z.1) := by
    refine Prod.ext rfl ?_
    apply SSet.stdSimplex.obj₀Equiv.injective
    exact hk
  rw [e, ← FunctorToTypes.comp, h1]
  rfl

lemma hv_fin2 (e : Fin 2) : e = 0 ∨ e = 1 := by
  fin_cases e <;> simp

/-- The vertex map of the prism. -/
def hvH (i j : Fin (m + 2)) (hij : i < j) : Fin (m + 1) × Fin 2 →o Fin (m + 2) where
  toFun ae := if ae.2 = 0 then j.succAbove ae.1 else i.succAbove ae.1
  monotone' := by
    rintro ⟨a, e⟩ ⟨a', e'⟩ ⟨ha, he⟩
    simp only
    rcases hv_fin2 e with rfl | rfl <;> rcases hv_fin2 e' with rfl | rfl
    · simpa using (Fin.strictMono_succAbove j).monotone ha
    · simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
      refine le_trans ?_ ((Fin.strictMono_succAbove i).monotone ha)
      rw [Fin.le_iff_val_le_val]
      simp only [Fin.succAbove, Fin.lt_iff_val_lt_val, Fin.coe_castSucc]
      rw [Fin.lt_iff_val_lt_val] at hij
      split_ifs <;> simp <;> omega
    · simp at he
    · simpa using (Fin.strictMono_succAbove i).monotone ha

/-- The prism map. -/
def hvh (i j : Fin (m + 2)) (hij : i < j) : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 1] where
  app := fun ⟨⟨d⟩⟩ => TypeCat.ofHom fun z =>
    SSet.stdSimplex.objMk ((hvH i j hij).comp (SSet.prodStdSimplex.objEquiv z))
  naturality := by
    rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ f
    rfl

lemma hv_ext {X : SSet.{u}} {N : ℕ} (f g : X ⟶ Δ[N])
    (H : ∀ (d : ℕ) (z : X _⦋d⦌) (l : Fin (d + 1)), f.app _ z l = g.app _ z l) : f = g := by
  apply NatTrans.ext
  funext n
  obtain ⟨⟨d⟩⟩ := n
  ext z l
  exact congrArg Fin.val (H d z l)

/-- The lift of a simplex, first coordinate. -/
def hvA (i : Fin (m + 2)) (him : (i : ℕ) < m + 1) {k : ℕ} (y : Fin (k + 1) →o Fin (m + 2)) :
    Fin (k + 1) →o Fin (m + 1) where
  toFun l := if h : (y l : ℕ) ≤ i then ⟨y l, by omega⟩ else ⟨(y l : ℕ) - 1, by have := (y l).isLt; omega⟩
  monotone' := by
    intro l l' hll
    have h3 : y l ≤ y l' := y.monotone hll
    rw [Fin.le_iff_val_le_val] at h3
    simp only
    split_ifs with h1 h2 h2 <;> simp only [Fin.le_iff_val_le_val] <;> omega

/-- The lift of a simplex, second coordinate. -/
def hvE (i : Fin (m + 2)) {k : ℕ} (y : Fin (k + 1) →o Fin (m + 2)) : Fin (k + 1) →o Fin 2 where
  toFun l := if (y l : ℕ) ≤ i then 0 else 1
  monotone' := by
    intro l l' hll
    have h3 : y l ≤ y l' := y.monotone hll
    rw [Fin.le_iff_val_le_val] at h3
    simp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · decide
    · omega
    · exact le_rfl

lemma hvh_app (i j : Fin (m + 2)) (hij : i < j) {n : ℕ} (z : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋n⦌)
    (k : Fin (n + 1)) :
    (hvh i j hij).app _ z k = if z.2 k = 0 then j.succAbove (z.1 k) else i.succAbove (z.1 k) :=
  rfl

end

theorem OMA.solution : type_of% @OMA.S_mo_290942.main := by
  intro m i j hij
  have him : (i : ℕ) < m + 1 := by
    have := j.isLt; rw [Fin.lt_iff_val_lt_val] at hij; omega
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h, h0, h1⟩
    let i' : Fin (m + 1) := ⟨i, him⟩
    let z : (Δ[m] ⊗ Δ[1] : SSet) _⦋1⦌ :=
      (SSet.stdSimplex.objMk (OrderHom.const _ i'), SSet.stdSimplex.objMk OrderHom.id)
    have hz0 := hv_end0 h i h0 z 0 rfl
    have hz1 := hv_end1 h j h1 z 1 rfl
    have hmono : h.app _ z 0 ≤ h.app _ z 1 :=
      SSet.stdSimplex.monotone_apply (h.app _ z) (show (0 : Fin 2) ≤ 1 by decide)
    rw [hz0, hz1] at hmono
    have ha : i.succAbove i' = i'.succ :=
      Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_iff_val_le_val]; simp [i'])
    have hb : j.succAbove i' = i'.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_iff_val_lt_val] at hij ⊢; simpa [i'] using hij)
    change i.succAbove i' ≤ j.succAbove i' at hmono
    rw [ha, hb, Fin.le_iff_val_le_val] at hmono
    simp at hmono
  · refine ⟨hvh i j hij, ⟨?_, ?_⟩, ?_⟩
    · refine hv_ext _ _ fun d z l => ?_
      rw [FunctorToTypes.comp, hvh_app]
      rfl
    · refine hv_ext _ _ fun d z l => ?_
      rw [FunctorToTypes.comp, hvh_app]
      rfl
    · rintro h' ⟨h0, h1⟩
      refine hv_ext _ _ fun d z l => ?_
      rw [hvh_app]
      rcases hv_fin2 (z.2 l) with hl | hl
      · rw [hv_end0 h' j h0 z l hl, if_pos hl]
      · rw [hv_end1 h' i h1 z l hl, if_neg (by rw [hl]; decide)]
  · intro h h0 h1 k y
    have hij' := hij
    rw [Fin.lt_iff_val_lt_val] at hij'
    let yo : Fin (k + 1) →o Fin (m + 2) := ⟨fun l => y l, SSet.stdSimplex.monotone_apply y⟩
    refine ⟨(SSet.stdSimplex.objMk (hvA i him yo), SSet.stdSimplex.objMk (hvE i yo)), ?_⟩
    apply DFunLike.ext
    intro l
    by_cases hl : (y l : ℕ) ≤ i
    · refine (hv_end0 h j h0 ((SSet.stdSimplex.objMk (hvA i him yo),
        SSet.stdSimplex.objMk (hvE i yo)) : (Δ[m] ⊗ Δ[1] : SSet) _⦋k⦌) l
        (by simp only [SSet.stdSimplex.objMk_apply, hvE, yo, OrderHom.coe_mk, if_pos hl])).trans ?_
      apply Fin.ext
      simp only [SSet.stdSimplex.objMk_apply, hvA, yo, OrderHom.coe_mk, dif_pos hl]
      rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_iff_val_lt_val]; simp; omega)]
      simp
    · refine (hv_end1 h i h1 ((SSet.stdSimplex.objMk (hvA i him yo),
        SSet.stdSimplex.objMk (hvE i yo)) : (Δ[m] ⊗ Δ[1] : SSet) _⦋k⦌) l
        (by simp only [SSet.stdSimplex.objMk_apply, hvE, yo, OrderHom.coe_mk, if_neg hl])).trans ?_
      apply Fin.ext
      simp only [SSet.stdSimplex.objMk_apply, hvA, yo, OrderHom.coe_mk, dif_neg hl]
      rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_iff_val_le_val]; simp; omega)]
      simp
      omega
