import OMAStatements.S_mo_428212
import Mathlib

open OMA.S_mo_428212

theorem rt1_hall {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) :
    ∀ s : Set V, s.ncard ≤ (⋃ x ∈ s, G.neighborSet x).ncard := by
  classical
  intro s
  set T := ⋃ x ∈ s, G.neighborSet x with hT
  have key := Finset.card_mul_le_card_mul (r := G.Adj) (s := s.toFinset) (t := T.toFinset)
    (m := d) (n := d) ?_ ?_
  · rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
    exact Nat.le_of_mul_le_mul_right key hd
  · intro a ha
    have hsub : G.neighborFinset a ⊆ T.toFinset.bipartiteAbove G.Adj a := by
      intro b hb
      rw [SimpleGraph.mem_neighborFinset] at hb
      simp only [Finset.bipartiteAbove, Finset.mem_filter, Set.mem_toFinset, hT, Set.mem_iUnion,
        SimpleGraph.mem_neighborSet]
      exact ⟨⟨a, by simpa using ha, hb⟩, hb⟩
    calc d = (G.neighborFinset a).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hreg a]
      _ ≤ _ := Finset.card_le_card hsub
  · intro b hb
    have hsub : s.toFinset.bipartiteBelow G.Adj b ⊆ G.neighborFinset b := by
      intro a ha
      simp only [Finset.bipartiteBelow, Finset.mem_filter] at ha
      rw [SimpleGraph.mem_neighborFinset]
      exact ha.2.symm
    calc _ ≤ (G.neighborFinset b).card := Finset.card_le_card hsub
      _ = d := by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg b]

theorem rt1_pm {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hd : 1 ≤ d) (hcol : G.Colorable 2) (hreg : G.IsRegularOfDegree d) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  obtain ⟨C⟩ := hcol
  have hb : G.IsBipartiteWith {v | C v = 0} {v | C v = 1} := by
    refine ⟨Set.disjoint_left.2 fun v h0 h1 => ?_, fun v w hadj => ?_⟩
    · simp only [Set.mem_ofPred_eq] at h0 h1
      rw [h0] at h1
      exact absurd h1 (by decide)
    · have hne := C.valid hadj
      simp only [Set.mem_ofPred_eq]
      generalize C v = a at hne
      generalize C w = b at hne
      fin_cases a <;> fin_cases b <;> simp_all
  exact SimpleGraph.exists_isPerfectMatching_of_forall_ncard_le hb (rt1_hall G d hd hreg)

theorem rt1_decomp {V : Type} [Fintype V] : ∀ (d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Colorable 2 → G.IsRegularOfDegree d →
    ∃ M : Fin d → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ u v, G.Adj u v → ∃! i, (M i).Adj u v := by
  intro d
  induction d with
  | zero =>
    intro G _ hcol hreg
    refine ⟨Fin.elim0, fun i => i.elim0, fun u v h => ?_⟩
    exfalso
    have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).2 h
    have h0 : (G.neighborFinset u).card = 0 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u]
    rw [Finset.card_eq_zero.1 h0] at hv
    simp at hv
  | succ d ih =>
    intro G _ hcol hreg
    classical
    obtain ⟨M, hM⟩ := rt1_pm G (d+1) (by omega) hcol hreg
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
    let G' : SimpleGraph V :=
      { Adj := fun u v => G.Adj u v ∧ ¬ M.Adj u v
        symm := ⟨fun u v h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
        loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩ }
    have hle : G' ≤ G := fun u v h => h.1
    have hcol' : G'.Colorable 2 := hcol.mono_left hle
    have hreg' : G'.IsRegularOfDegree d := by
      intro v
      obtain ⟨w0, hw0, huniq⟩ := hM v
      have hset : G'.neighborFinset v = (G.neighborFinset v).erase w0 := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun e => h2 (e ▸ hw0), h1⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h2, fun h => h1 (huniq w h)⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_erase_of_mem
        ((G.mem_neighborFinset v w0).2 (M.adj_sub hw0)), SimpleGraph.card_neighborFinset_eq_degree,
        hreg v]
      rfl
    obtain ⟨M', hM'p, hM'u⟩ := ih G' hcol' hreg'
    let lift : G'.Subgraph → G.Subgraph := fun N =>
      { verts := N.verts, Adj := N.Adj, adj_sub := fun h => hle (N.adj_sub h),
        edge_vert := N.edge_vert, symm := N.symm }
    refine ⟨Fin.cons M (fun i => lift (M' i)), fun i => ?_, fun u v huv => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        exact SimpleGraph.Subgraph.isPerfectMatching_iff.2 hM
      · simp only [Fin.cons_succ]
        have := hM'p i
        rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at this ⊢
        exact this
    · by_cases hm : M.Adj u v
      · refine ⟨0, by simpa using hm, fun j hj => ?_⟩
        revert hj
        refine Fin.cases (fun _ => rfl) (fun i hi => ?_) j
        simp only [Fin.cons_succ] at hi
        exact absurd hm ((M' i).adj_sub hi).2
      · have h' : G'.Adj u v := ⟨huv, hm⟩
        obtain ⟨i, hi, hiu⟩ := hM'u u v h'
        refine ⟨i.succ, by simpa using hi, fun j hj => ?_⟩
        revert hj
        refine Fin.cases (fun h0 => ?_) (fun k hk => ?_) j
        · simp only [Fin.cons_zero] at h0
          exact absurd h0 hm
        · simp only [Fin.cons_succ] at hk
          rw [hiu k hk]

theorem OMA.solution : type_of% @OMA.S_mo_428212.main := by
  intro V _ _ G _ hcol
  constructor
  · rintro ⟨d, hreg⟩
    exact ⟨d, rt1_decomp d G hcol hreg⟩
  · rintro ⟨k, M, hM, huniq⟩
    refine ⟨k, fun v => ?_⟩
    have hpm : ∀ i, ∃! w, (M i).Adj v w := fun i =>
      SimpleGraph.Subgraph.isPerfectMatching_iff.1 (hM i) v
    let f : Fin k → V := fun i => (hpm i).choose
    have hf : ∀ i, (M i).Adj v (f i) := fun i => (hpm i).choose_spec.1
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have : (G.neighborFinset v) = Finset.univ.image f := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro h
        obtain ⟨i, hi, -⟩ := huniq v w h
        exact ⟨i, ((hpm i).choose_spec.2 w hi).symm⟩
      · rintro ⟨i, rfl⟩
        exact (M i).adj_sub (hf i)
    rw [this, Finset.card_image_of_injective _ (fun i j hij => ?_), Finset.card_univ,
      Fintype.card_fin]
    have h1 := hf i
    have h2 := hf j
    rw [hij] at h1
    obtain ⟨l, -, hl⟩ := huniq v (f j) ((M j).adj_sub h2)
    rw [hl i h1, hl j h2]
