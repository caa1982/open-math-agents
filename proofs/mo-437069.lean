import OMAStatements.S_mo_437069
import Mathlib

open OMA.S_mo_437069

theorem rt1_pred {V : Type*} {G : SimpleGraph V} (hc : G.Connected) {v w : V} {i : ℕ}
    (h : G.dist v w = i + 1) : ∃ u, G.Adj u w ∧ G.dist v u = i := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist w v
  rw [SimpleGraph.dist_comm, h] at hp
  cases p with
  | nil => simp at hp
  | @cons _ u _ hadj q =>
    refine ⟨u, hadj.symm, ?_⟩
    have h1 : G.dist u v ≤ q.length := SimpleGraph.dist_le q
    simp only [SimpleGraph.Walk.length_cons] at hp
    have h2 : G.dist v w ≤ G.dist v u + G.dist u w := hc.dist_triangle
    have h3 : G.dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hadj.symm
    rw [SimpleGraph.dist_comm] at h1
    omega

theorem rt1_moore {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (d : ℕ) (hreg : G.IsRegularOfDegree d) (v : V) (r : ℕ) :
    (reachedVertices G v r).card ≤ 1 + d * ∑ i ∈ Finset.range r, (d - 1) ^ i := by
  classical
  let S : ℕ → Finset V := fun i => Finset.univ.filter (fun w => G.dist v w = i)
  have hS0 : (S 0).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [hc.dist_eq_zero_iff] at ha hb
    rw [← ha, ← hb]
  have hstep : ∀ i, (S (i+1)).card ≤
      ∑ u ∈ S i, ((G.neighborFinset u).filter (fun w => G.dist v w = i + 1)).card := by
    intro i
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro w hw
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨u, hu, hdu⟩ := rt1_pred hc hw
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset, S]
    exact ⟨u, hdu, hu, hw⟩
  have hdeg : ∀ u, ((G.neighborFinset u).filter (fun w => G.dist v w = 1)).card ≤ d := by
    intro u
    refine (Finset.card_filter_le _ _).trans ?_
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u]
  have hdeg' : ∀ j u, u ∈ S (j+1) →
      ((G.neighborFinset u).filter (fun w => G.dist v w = j + 2)).card ≤ d - 1 := by
    intro j u hu
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨x, hx, hdx⟩ := rt1_pred hc hu
    have hsub : (G.neighborFinset u).filter (fun w => G.dist v w = j + 2) ⊆
        (G.neighborFinset u).erase x := by
      intro w hw
      simp only [Finset.mem_filter] at hw
      refine Finset.mem_erase.2 ⟨fun e => ?_, hw.1⟩
      rw [e] at hw
      omega
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_erase_of_mem (by simpa using hx.symm), SimpleGraph.card_neighborFinset_eq_degree,
      hreg u]
  have hS : ∀ i, (S (i+1)).card ≤ d * (d - 1) ^ i := by
    intro i
    induction i with
    | zero =>
      refine (hstep 0).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ d (fun u _ => hdeg u)).trans ?_
      rw [smul_eq_mul, pow_zero, mul_one]
      nlinarith
    | succ j ih =>
      refine (hstep (j+1)).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (d - 1) (fun u hu => hdeg' j u hu)).trans ?_
      rw [smul_eq_mul, pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul_right _ ih
  have hsub : reachedVertices G v r ⊆ (Finset.range (r+1)).biUnion S := by
    intro w hw
    simp only [reachedVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [Finset.mem_biUnion, Finset.mem_range, S, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨_, Nat.lt_succ_of_le hw, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  exact add_le_add hS0 (Finset.sum_le_sum fun i _ => hS i)

theorem rt1_arith (l r : ℕ) (hl : 2 ≤ l) :
    1 + (l + 1) * ∑ i ∈ Finset.range r, (l + 1 - 1) ^ i ≤ 3 * l ^ r := by
  simp only [Nat.add_sub_cancel]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    have : (l + 1) * l ^ r + 3 * l ^ r ≤ 3 * (l ^ r * l) := by nlinarith [Nat.zero_le (l ^ r)]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_437069.main := by
  intro V _ G _ hc d hreg v r
  refine ⟨rt1_moore G hc d hreg v r, fun l M p hl hd hlr hcard => ?_⟩
  have hb := rt1_moore G hc d hreg v r
  subst hd
  have h3 := rt1_arith l r hl
  have hball : (reachedVertices G v r).card ≤ 3 * M := by omega
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  rw [hcard] at hV
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp at hV
    · exact h
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h; simp at hV
    · exact h
  rw [hcard]
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hpr : (0:ℝ) < p := by exact_mod_cast hp
  have hballr : ((reachedVertices G v r).card : ℝ) ≤ 3 * M := by exact_mod_cast hball
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hMr hpr]
