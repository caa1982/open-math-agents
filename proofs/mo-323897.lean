import OMAStatements.S_mo_323897
import Mathlib

open OMA.S_mo_323897

namespace HV27M

variable {n k : ℕ} {G : SimpleGraph (Fin n)} {color : Fin n → Fin n → Fin k} {wanted : Fin n → Fin k}

lemma wanted_eq (hs : ∀ u v, G.Adj u v → color u v = color v u) {M : G.Subgraph}
    (hM : Realizes color wanted M) {u v : Fin n} (h : M.Adj u v) : wanted u = wanted v := by
  have h1 := hM.2 u v h
  have h2 := hM.2 v u h.symm
  rw [← h1, ← h2]; exact hs u v (M.adj_sub h)

def fwdSub (M : G.Subgraph) (hM : Realizes color wanted M) (a : Fin k) :
    (colorGraph G color wanted a).Subgraph where
  verts := Set.univ
  Adj x y := M.Adj x.1 y.1
  adj_sub := by
    intro x y h
    refine ⟨M.adj_sub h, ?_, ?_⟩
    · rw [hM.2 _ _ h, x.2]
    · rw [hM.2 _ _ h.symm, y.2]
  edge_vert := fun _ => trivial
  symm := ⟨fun _ _ h => h.symm⟩

lemma fwd_pm (hs : ∀ u v, G.Adj u v → color u v = color v u) (M : G.Subgraph)
    (hM : Realizes color wanted M) (a : Fin k) : (fwdSub M hM a).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro x
  obtain ⟨w, hw, huniq⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.1 hM.1 x.1
  have hwa : wanted w = a := (wanted_eq hs hM hw).symm.trans x.2
  exact ⟨⟨w, hwa⟩, hw, fun y hy => Subtype.ext (huniq y.1 hy)⟩

def bwdSub (N : (a : Fin k) → (colorGraph G color wanted a).Subgraph) : G.Subgraph where
  verts := Set.univ
  Adj u v := ∃ a, ∃ (hu : wanted u = a) (hv : wanted v = a), (N a).Adj ⟨u, hu⟩ ⟨v, hv⟩
  adj_sub := by
    rintro u v ⟨a, hu, hv, h⟩
    exact ((N a).adj_sub h).1
  edge_vert := fun _ => trivial
  symm := ⟨by
    rintro u v ⟨a, hu, hv, h⟩
    exact ⟨a, hv, hu, h.symm⟩⟩

lemma bwd_real (N : (a : Fin k) → (colorGraph G color wanted a).Subgraph)
    (hN : ∀ a, (N a).IsPerfectMatching) : Realizes color wanted (bwdSub N) := by
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro u
    obtain ⟨y, hy, huniq⟩ :=
      SimpleGraph.Subgraph.isPerfectMatching_iff.1 (hN (wanted u)) ⟨u, rfl⟩
    refine ⟨y.1, ⟨wanted u, rfl, y.2, hy⟩, ?_⟩
    rintro v ⟨b, hu, hv, h⟩
    subst hu
    have := huniq ⟨v, hv⟩ h
    rw [← this]
  · rintro u v ⟨a, hu, hv, h⟩
    rw [hu]; exact ((N a).adj_sub h).2.1

noncomputable def theEquiv (hs : ∀ u v, G.Adj u v → color u v = color v u) :
    {M : G.Subgraph // Realizes color wanted M} ≃
      ((a : Fin k) → {M : (colorGraph G color wanted a).Subgraph // M.IsPerfectMatching}) where
  toFun M a := ⟨fwdSub M.1 M.2 a, fwd_pm hs M.1 M.2 a⟩
  invFun N := ⟨bwdSub (fun a => (N a).1), bwd_real (fun a => (N a).1) (fun a => (N a).2)⟩
  left_inv M := by
    apply Subtype.ext
    apply SimpleGraph.Subgraph.ext
    · show Set.univ = M.1.verts
      exact (Set.eq_univ_of_forall M.2.1.2).symm
    · funext u v
      show (∃ a, ∃ (hu : wanted u = a) (hv : wanted v = a), M.1.Adj u v) = M.1.Adj u v
      apply propext
      constructor
      · rintro ⟨a, hu, hv, h⟩
        exact h
      · intro h
        exact ⟨wanted u, rfl, (wanted_eq hs M.2 h).symm, h⟩
  right_inv N := by
    funext a
    apply Subtype.ext
    apply SimpleGraph.Subgraph.ext
    · show Set.univ = (N a).1.verts
      exact (Set.eq_univ_of_forall (N a).2.2).symm
    · funext x y
      show (∃ b, ∃ (hu : wanted x.1 = b) (hv : wanted y.1 = b), (N b).1.Adj ⟨x.1, hu⟩ ⟨y.1, hv⟩)
        = (N a).1.Adj x y
      apply propext
      constructor
      · rintro ⟨b, hu, hv, h⟩
        have hb : b = a := hu.symm.trans x.2
        subst hb
        exact h
      · intro h
        exact ⟨a, x.2, y.2, h⟩

end HV27M

theorem OMA.solution : type_of% @OMA.S_mo_323897.main := by
  intro n k G color wanted hs
  exact ⟨HV27M.theEquiv hs⟩
