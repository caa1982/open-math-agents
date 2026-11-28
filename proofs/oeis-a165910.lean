import OMAStatements.S_oeis_a165910
import Mathlib

open OMA.S_oeis_a165910

def NN (t : Tree) : ℕ := (nodes t).length
def DS (t : Tree) : ℕ := ((nodes t).map (depth t)).sum
def VS (t : Tree) : ℕ := ((nodes t).map fun u => ((nodes t).map fun v => dist t u v).sum).sum

theorem hsum {α : Type} (L : List α) (f : α → ℕ) (c : ℕ) :
    (L.map fun x => c + f x).sum = c * L.length + (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

theorem hsum' {α : Type} (L : List α) (f : α → ℕ) (c : ℕ) :
    (L.map fun x => f x + c).sum = (L.map f).sum + c * L.length := by
  have := hsum L f c
  simp only [add_comm c] at this
  rw [this]; ring

theorem NN_attach (s t : Tree) : NN (.attach s t) = NN s + NN t := by
  simp [NN, nodes]

theorem DS_attach (s t : Tree) : DS (.attach s t) = DS s + DS t + NN t := by
  simp only [DS, NN, nodes, List.map_append, List.map_map, List.sum_append, Function.comp_def,
    depth]
  rw [hsum']; ring

theorem VS_attach (s t : Tree) : VS (.attach s t) =
    VS s + VS t + 2 * (NN t * DS s + NN s * NN t + NN s * DS t) := by
  simp only [VS, DS, NN, nodes, List.map_append, List.map_map, List.sum_append, Function.comp_def,
    OMA.S_oeis_a165910.dist]
  have e1 : ∀ p, ((nodes t).map fun q => depth s p + 1 + depth t q).sum =
      (depth s p + 1) * (nodes t).length + ((nodes t).map (depth t)).sum := fun p =>
    hsum (nodes t) (depth t) (depth s p + 1)
  have e2 : ∀ q, ((nodes s).map fun p => depth t q + 1 + depth s p).sum =
      (depth t q + 1) * (nodes s).length + ((nodes s).map (depth s)).sum := fun q =>
    hsum (nodes s) (depth s) (depth t q + 1)
  simp only [e1, e2, add_mul, one_mul, List.sum_map_add, List.sum_map_mul_right, List.map_const',
    List.sum_replicate, smul_eq_mul]
  ring

def Nf (j : ℕ) : ℕ := NN (fibTree j)
def Df (j : ℕ) : ℕ := DS (fibTree j)
def Vf (j : ℕ) : ℕ := VS (fibTree j)

theorem rN (j : ℕ) : Nf (j + 2) = Nf (j + 1) + Nf j := NN_attach _ _
theorem rD (j : ℕ) : Df (j + 2) = Df (j + 1) + Df j + Nf j := DS_attach _ _
theorem rV (j : ℕ) : Vf (j + 2) = Vf (j + 1) + Vf j +
    2 * (Nf j * Df (j + 1) + Nf (j + 1) * Nf j + Nf (j + 1) * Df j) := VS_attach _ _

theorem Veven (j : ℕ) : 2 ∣ Vf j ∧ 2 ∣ Vf (j + 1) := by
  induction j with
  | zero => exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
  | succ j ih =>
    refine ⟨ih.2, ?_⟩
    rw [rV]
    exact dvd_add (dvd_add ih.2 ih.1) (dvd_mul_right _ _)

noncomputable def nq (j : ℕ) : ℚ := Nf j
noncomputable def dq (j : ℕ) : ℚ := Df j
noncomputable def vq (j : ℕ) : ℚ := (Vf j : ℚ) / 2

theorem qN (j : ℕ) : nq (j + 2) = nq (j + 1) + nq j := by simp only [nq, rN]; push_cast; ring
theorem qD (j : ℕ) : dq (j + 2) = dq (j + 1) + dq j + nq j := by
  simp only [dq, nq, rD]; push_cast; ring
theorem qV (j : ℕ) : vq (j + 2) = vq (j + 1) + vq j + nq j * dq (j + 1) + nq (j + 1) * nq j +
    nq (j + 1) * dq j := by
  simp only [vq, nq, dq, rV]; push_cast; ring

theorem aq (k : ℕ) : (a k : ℚ) = vq (k + 1) := by
  simp only [a, vq]
  show ((Vf (k + 1) / 2 : ℕ) : ℚ) = _
  rw [Nat.cast_div (Veven (k + 1)).1 (by norm_num)]
  norm_num

theorem rec8 (j : ℕ) : vq (j + 8) - 5 * vq (j + 7) + 3 * vq (j + 6) + 14 * vq (j + 5) -
    10 * vq (j + 4) - 14 * vq (j + 3) + 5 * vq (j + 2) + 3 * vq (j + 1) - vq j = 0 := by
  have v8 : vq (j + 8) = _ := qV (j + 6)
  have v7 : vq (j + 7) = _ := qV (j + 5)
  have v6 : vq (j + 6) = _ := qV (j + 4)
  have v5 : vq (j + 5) = _ := qV (j + 3)
  have v4 : vq (j + 4) = _ := qV (j + 2)
  have v3 : vq (j + 3) = _ := qV (j + 1)
  have v2 : vq (j + 2) = _ := qV j
  have d7 : dq (j + 7) = _ := qD (j + 5)
  have d6 : dq (j + 6) = _ := qD (j + 4)
  have d5 : dq (j + 5) = _ := qD (j + 3)
  have d4 : dq (j + 4) = _ := qD (j + 2)
  have d3 : dq (j + 3) = _ := qD (j + 1)
  have d2 : dq (j + 2) = _ := qD j
  have n7 : nq (j + 7) = _ := qN (j + 5)
  have n6 : nq (j + 6) = _ := qN (j + 4)
  have n5 : nq (j + 5) = _ := qN (j + 3)
  have n4 : nq (j + 4) = _ := qN (j + 2)
  have n3 : nq (j + 3) = _ := qN (j + 1)
  have n2 : nq (j + 2) = _ := qN j
  rw [v8, v7, v6, v5, v4, v3, v2, d7, d6, d5, d4, d3, d2, n7, n6, n5, n4, n3, n2]
  ring

theorem avals : a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 4 ∧ a 3 = 18 ∧ a 4 = 62 ∧ a 5 = 210 ∧ a 6 = 666 ∧
    a 7 = 2063 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a165910.main := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := avals
  have hq : ∀ F : PowerSeries ℚ, F * ((1 - X ^ 2 - X) * (1 + X) ^ 2 * (X ^ 2 - 3 * X + 1) ^ 2) =
      F - C (5 : ℚ) * (F * X ^ 1) + C (3 : ℚ) * (F * X ^ 2) + C (14 : ℚ) * (F * X ^ 3) -
        C (10 : ℚ) * (F * X ^ 4) - C (14 : ℚ) * (F * X ^ 5) + C (5 : ℚ) * (F * X ^ 6) +
        C (3 : ℚ) * (F * X ^ 7) - F * X ^ 8 := by
    intro F; simp only [map_ofNat]; ring
  have hr : (X * (1 - X + X ^ 2 - 2 * X ^ 3) : PowerSeries ℚ) =
      C (1 : ℚ) * X ^ 1 - C (1 : ℚ) * X ^ 2 + C (1 : ℚ) * X ^ 3 - C (2 : ℚ) * X ^ 4 := by
    simp only [map_ofNat, map_one]; ring
  rw [hq, hr]
  ext n
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_C_mul, coeff_mk]
  by_cases hn : n < 8
  · interval_cases n <;> simp only [coeff_C, v0, v1, v2, v3, v4, v5, v6, v7] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have r := rec8 (m + 1)
    simp only [show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega,
      show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega,
      show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega,
      show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega, show 1 ≤ m + 8 by omega,
      show 2 ≤ m + 8 by omega, show 3 ≤ m + 8 by omega, show 4 ≤ m + 8 by omega,
      show 5 ≤ m + 8 by omega, show 6 ≤ m + 8 by omega, show 7 ≤ m + 8 by omega,
      show 8 ≤ m + 8 by omega, if_true, aq, coeff_C]
    norm_num
    ring_nf at r ⊢
    linarith
