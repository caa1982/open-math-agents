import OMAStatements.S_mo_403555
import Mathlib

open OMA.S_mo_403555
open Matrix

namespace HV22M403555

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma lap_off (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (h : x ≠ y) :
    G.lapMatrix ℝ x y = if G.Adj x y then -1 else 0 := by
  unfold SimpleGraph.lapMatrix SimpleGraph.degMatrix
  rw [Matrix.sub_apply, Matrix.diagonal_apply_ne _ h, SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

lemma vec_ne {A : Matrix V V ℝ} (hA : A.IsHermitian) (j : V) :
    (⇑(hA.eigenvectorBasis j) : V → ℝ) ≠ 0 := by
  intro h
  apply hA.eigenvectorBasis.orthonormal.ne_zero j
  ext k
  simpa using congrFun h k

/-- A real symmetric matrix whose eigenvalues all lie in a two-element set is annihilated by the
corresponding quadratic. -/
lemma quad_zero {A : Matrix V V ℝ} (hA : A.IsHermitian) (a b : ℝ)
    (hv : ∀ j, hA.eigenvalues j = a ∨ hA.eigenvalues j = b) :
    (A - a • 1) * (A - b • 1) = 0 := by
  set U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ) with hUdef
  have hcol : (A - a • 1) * (A - b • 1) * U = 0 := by
    ext i j
    have hb := hA.mulVec_eigenvectorBasis j
    have inner : (A - b • 1) *ᵥ ⇑(hA.eigenvectorBasis j) =
        (hA.eigenvalues j - b) • ⇑(hA.eigenvectorBasis j) := by
      rw [Matrix.sub_mulVec, hb, Matrix.smul_mulVec, Matrix.one_mulVec, ← sub_smul]
    have key : ((A - a • 1) * (A - b • 1)) *ᵥ ⇑(hA.eigenvectorBasis j) = 0 := by
      rw [← Matrix.mulVec_mulVec, inner, Matrix.mulVec_smul, Matrix.sub_mulVec, hb,
        Matrix.smul_mulVec, Matrix.one_mulVec, ← sub_smul, smul_smul]
      rcases hv j with h | h <;> rw [h] <;> simp
    have := congrFun key i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hUdef] using this
  have hU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.1 hA.eigenvectorUnitary.2
  calc (A - a • 1) * (A - b • 1) = (A - a • 1) * (A - b • 1) * (U * star U) := by
        rw [hU, Matrix.mul_one]
    _ = 0 := by rw [← Matrix.mul_assoc, hcol, Matrix.zero_mul]

lemma e0_eq {A : Matrix V V ℝ} (hA : A.IsHermitian) (i : Fin (Fintype.card V)) :
    hA.eigenvalues₀ i = hA.eigenvalues ((Fintype.equivOfCardEq (Fintype.card_fin _)) i) := by
  unfold Matrix.IsHermitian.eigenvalues; simp

lemma conn_top (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (h2 : 2 ≤ Fintype.card V)
    (hs : (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩ =
      (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩) : G = ⊤ := by
  set hA := G.isHermitian_lapMatrix ℝ
  set a := hA.eigenvalues₀ ⟨0, by omega⟩
  set b := hA.eigenvalues₀ ⟨Fintype.card V - 1, by omega⟩
  have hle : ∀ x y : Fin (Fintype.card V), x.val ≤ y.val →
      hA.eigenvalues₀ y ≤ hA.eigenvalues₀ x :=
    fun x y h => hA.eigenvalues₀_antitone (Fin.le_iff_val_le_val.2 h)
  have hv0 : ∀ i : Fin (Fintype.card V), hA.eigenvalues₀ i = a ∨ hA.eigenvalues₀ i = b := by
    intro i
    by_cases hi : i.val ≤ Fintype.card V - 2
    · left
      have h1 := hle ⟨0, by omega⟩ i (Nat.zero_le _)
      have h3 := hle i ⟨Fintype.card V - 2, by omega⟩ hi
      have : hA.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ = a := hs.symm
      linarith
    · right
      have : i = ⟨Fintype.card V - 1, by omega⟩ := Fin.ext (by have := i.2; simp; omega)
      rw [this]
  have hv : ∀ j, hA.eigenvalues j = a ∨ hA.eigenvalues j = b := fun j => hv0 _
  have hP := quad_zero hA a b hv
  have E : ∀ (c : ℝ) (x y : V), x ≠ y →
      (G.lapMatrix ℝ - c • (1 : Matrix V V ℝ)) x y = if G.Adj x y then -1 else 0 := by
    intro c x y h
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero, sub_zero,
      lap_off G h]
  have trans : ∀ u v w, u ≠ v → G.Adj u w → G.Adj w v → G.Adj u v := by
    intro u v w huv huw hwv
    by_contra hnot
    have hP' := congrFun (congrFun hP u) v
    rw [Matrix.mul_apply] at hP'
    have hterm : ∀ x, 0 ≤ (G.lapMatrix ℝ - a • (1 : Matrix V V ℝ)) u x *
        (G.lapMatrix ℝ - b • (1 : Matrix V V ℝ)) x v := by
      intro x
      by_cases hxu : x = u
      · rw [hxu, E b u v huv, if_neg hnot, mul_zero]
      by_cases hxv : x = v
      · rw [hxv, E a u v huv, if_neg hnot, zero_mul]
      rw [E a u x (Ne.symm hxu), E b x v hxv]
      split_ifs <;> norm_num
    have hw : (G.lapMatrix ℝ - a • (1 : Matrix V V ℝ)) u w *
        (G.lapMatrix ℝ - b • (1 : Matrix V V ℝ)) w v = 1 := by
      rw [E a u w (G.ne_of_adj huw), E b w v (G.ne_of_adj hwv), if_pos huw, if_pos hwv]
      norm_num
    have hsum := Finset.single_le_sum (fun x _ => hterm x) (Finset.mem_univ w)
    rw [hw] at hsum
    simp only [Matrix.zero_apply] at hP'
    linarith
  have R : ∀ u v, G.Reachable u v → u = v ∨ G.Adj u v := by
    intro u v ⟨p⟩
    induction p with
    | nil => left; rfl
    | @cons x y z h p ih =>
      rcases ih with h' | h'
      · right; rw [← h']; exact h
      · by_cases hxz : x = z
        · left; exact hxz
        · right; exact trans _ _ _ hxz h h'
  ext u v
  simp only [SimpleGraph.top_adj]
  constructor
  · exact G.ne_of_adj
  · intro huv
    rcases R u v (hG.preconnected u v) with h | h
    · exact absurd h huv
    · exact h

lemma count_lem (m : ℕ) (hm : 2 ≤ m) (e : Fin m → ℝ) (c : ℝ) (hc : 0 < c) (anti : Antitone e)
    (hv : ∀ i, e i = 0 ∨ e i = c) (hs : ∑ i, e i = c * ((m : ℝ) - 1)) :
    e ⟨m - 2, by omega⟩ = c := by
  rcases hv ⟨m - 2, by omega⟩ with h | h
  · exfalso
    have h1 : e ⟨m - 1, by omega⟩ = 0 := by
      have := anti (Fin.mk_le_mk.2 (by omega) : (⟨m - 2, by omega⟩ : Fin m) ≤ ⟨m - 1, by omega⟩)
      rcases hv ⟨m - 1, by omega⟩ with h' | h'
      · exact h'
      · linarith
    have hle : ∀ i, e i ≤ c := fun i => by rcases hv i with h' | h' <;> linarith
    have hne : (⟨m - 2, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
      rw [Ne, Fin.mk.injEq]; omega
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({⟨m - 2, by omega⟩, ⟨m - 1, by omega⟩} : Finset (Fin m)))
      (f := fun i => c - e i) (fun i _ _ => by linarith [hle i])
    rw [Finset.sum_pair hne, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, hs, h, h1, nsmul_eq_mul] at hsub
    linarith
  · exact h

lemma lap_top [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).lapMatrix ℝ =
      (Fintype.card V : ℝ) • (1 : Matrix V V ℝ) - Matrix.of (fun _ _ => (1 : ℝ)) := by
  have hd : ∀ v : V, (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
    intro v
    have := SimpleGraph.degree_eq_sum_if_adj (R := ℕ) (G := ⊤) v
    rw [Nat.cast_id] at this
    rw [this]
    simp only [SimpleGraph.top_adj]
    rw [Finset.sum_boole, Nat.cast_id, ← Finset.card_univ]
    convert Finset.card_erase_of_mem (Finset.mem_univ v) using 2
    ext x; simp [eq_comm]
  ext i j
  by_cases h : i = j
  · rw [h]
    have hc : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨j⟩
    unfold SimpleGraph.lapMatrix SimpleGraph.degMatrix
    rw [Matrix.sub_apply, Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply, hd,
      Nat.cast_sub hc]
    simp
  · rw [lap_off _ h]
    simp [h]

lemma top_facts (h2 : 2 ≤ Fintype.card V) [DecidableRel (⊤ : SimpleGraph V).Adj] :
    ((⊤ : SimpleGraph V).isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩ -
      ((⊤ : SimpleGraph V).isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩
        = 0 := by
  set hA := (⊤ : SimpleGraph V).isHermitian_lapMatrix ℝ
  set L := (⊤ : SimpleGraph V).lapMatrix ℝ with hL
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast (by omega : 0 < Fintype.card V)
  have hJJ : Matrix.of (fun _ _ => (1 : ℝ)) * Matrix.of (fun _ _ => (1 : ℝ)) =
      n • (Matrix.of (fun _ _ => (1 : ℝ)) : Matrix V V ℝ) := by
    ext i j; simp [Matrix.mul_apply, hn]
  have hLL : L * L = n • L := by
    rw [hL, lap_top]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
      hJJ, smul_sub, smul_smul]
    module
  have hval : ∀ j, hA.eigenvalues j = 0 ∨ hA.eigenvalues j = n := by
    intro j
    have hb := hA.mulVec_eigenvectorBasis j
    have h1 : L *ᵥ (L *ᵥ ⇑(hA.eigenvectorBasis j)) = (n • L) *ᵥ ⇑(hA.eigenvectorBasis j) := by
      rw [Matrix.mulVec_mulVec, hLL]
    rw [Matrix.smul_mulVec, hb, Matrix.mulVec_smul, hb, smul_smul, smul_smul] at h1
    have h3 : (hA.eigenvalues j * hA.eigenvalues j - n * hA.eigenvalues j) •
        (⇑(hA.eigenvectorBasis j) : V → ℝ) = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 h3 with h4 | h4
    · have : hA.eigenvalues j * (hA.eigenvalues j - n) = 0 := by linarith
      rcases mul_eq_zero.1 this with h5 | h5
      · left; exact h5
      · right; linarith
    · exact absurd h4 (vec_ne hA j)
  have htr : L.trace = n * (n - 1) := by
    rw [hL, lap_top, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
    simp [Matrix.trace, hn]; ring
  have hsum : ∑ i, hA.eigenvalues₀ i = n * ((Fintype.card V : ℝ) - 1) := by
    have := hA.trace_eq_sum_eigenvalues
    rw [htr] at this
    have e2 : ∑ j, hA.eigenvalues j = ∑ i, hA.eigenvalues₀ i := by
      unfold Matrix.IsHermitian.eigenvalues
      exact Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm hA.eigenvalues₀
    rw [← e2, ← hn]
    simpa using this.symm
  have hv0 : ∀ i, hA.eigenvalues₀ i = 0 ∨ hA.eigenvalues₀ i = n := fun i => by
    rw [e0_eq]; exact hval _
  have hc := count_lem (Fintype.card V) h2 hA.eigenvalues₀ n hnpos hA.eigenvalues₀_antitone hv0
    hsum
  have h0 : hA.eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩ ≤ hA.eigenvalues₀ ⟨0, by omega⟩ :=
    hA.eigenvalues₀_antitone (Fin.mk_le_mk.2 (Nat.zero_le _))
  rcases hv0 ⟨0, by omega⟩ with h | h
  · rw [hc] at h0; linarith
  · rw [h, hc, sub_self]

end HV22M403555

theorem OMA.solution : type_of% @OMA.S_mo_403555.main := by
  intro V _ _ h
  refine ⟨?_, fun G hG => ⟨?_, fun h0 => ?_⟩⟩
  · unfold lapSpread
    exact @HV22M403555.top_facts V _ _ h (Classical.decRel _)
  · unfold lapSpread
    exact sub_nonneg.2 (Matrix.IsHermitian.eigenvalues₀_antitone _
      (Fin.mk_le_mk.2 (Nat.zero_le _)))
  · unfold lapSpread at h0
    exact @HV22M403555.conn_top V _ _ G (Classical.decRel _) hG h (sub_eq_zero.1 h0)
