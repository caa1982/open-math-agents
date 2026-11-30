import OMAStatements.S_mo_309159
import Mathlib

open OMA.S_mo_309159
open Matrix

/-- a sum over the pairs a < b of a symmetric function vanishing on the diagonal is half the
full double sum -/
lemma s19c_pairs {k : ℕ} (f : Fin k → Fin k → ℝ) (hs : ∀ a b, f a b = f b a) (hd : ∀ a, f a a = 0) :
    ∑ t : Pairs k, f t.1.1 t.1.2 = (1 / 2) * ∑ a, ∑ b, f a b := by
  have h1 : ∑ t : Pairs k, f t.1.1 t.1.2 =
      ∑ x : Fin k × Fin k, if x.1 < x.2 then f x.1 x.2 else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun x : Fin k × Fin k => by simp) (fun x => f x.1 x.2)).symm
  have h2 : ∑ x : Fin k × Fin k, (if x.1 < x.2 then f x.1 x.2 else 0) =
      ∑ x : Fin k × Fin k, (if x.2 < x.1 then f x.1 x.2 else 0) := by
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun x => ?_
    rcases x with ⟨a, b⟩
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
    by_cases h : a < b <;> simp [h, hs a b]
  have h3 : ∑ a, ∑ b, f a b = ∑ x : Fin k × Fin k, f x.1 x.2 := (Fintype.sum_prod_type' _).symm
  have h4 : ∑ x : Fin k × Fin k, f x.1 x.2 =
      ∑ x : Fin k × Fin k, ((if x.1 < x.2 then f x.1 x.2 else 0) +
        (if x.2 < x.1 then f x.1 x.2 else 0)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases lt_trichotomy x.1 x.2 with h | h | h
    · rw [if_pos h, if_neg (lt_asymm h), add_zero]
    · rw [if_neg (by rw [h]; exact lt_irrefl _), if_neg (by rw [h]; exact lt_irrefl _), h, hd,
        add_zero]
    · rw [if_neg (lt_asymm h), if_pos h, zero_add]
  rw [h3, h4, Finset.sum_add_distrib, ← h2, ← h1]
  ring

lemma s19c_entry {k : ℕ} (Y : Matrix (Fin k) (Fin k) ℝ) (hsym : ∀ a b, Y a b = Y b a)
    (i p j q : Fin k) (hip : i < p) (hjq : j < q) :
    entry Y i p j q = Y i j * (if p = q then 1 else 0) + (if i = j then 1 else 0) * Y p q -
      Y i q * (if p = j then 1 else 0) - (if i = q then 1 else 0) * Y p j := by
  have s1 := hsym i j
  have s2 := hsym p q
  have s3 := hsym i q
  have s4 := hsym p j
  have hip' := Fin.lt_def.mp hip
  have hjq' := Fin.lt_def.mp hjq
  unfold entry
  split_ifs <;> (try subst_vars) <;>
    first | linarith | contradiction | (exfalso; simp only [Fin.lt_def, Fin.ext_iff] at *; omega)

lemma s19c_one {k : ℕ} (i p j q : Fin k) (hip : i < p) (hjq : j < q) :
    (if i = j then (1 : ℝ) else 0) * (if p = q then 1 else 0) -
      (if i = q then 1 else 0) * (if p = j then 1 else 0) =
      if (⟨(i, p), hip⟩ : Pairs k) = ⟨(j, q), hjq⟩ then 1 else 0 := by
  have e : ((⟨(i, p), hip⟩ : Pairs k) = ⟨(j, q), hjq⟩) ↔ (i = j ∧ p = q) := by
    simp [Subtype.ext_iff]
  rw [if_congr e rfl rfl]
  by_cases h1 : i = j ∧ p = q
  · obtain ⟨rfl, rfl⟩ := h1
    have : i ≠ p := ne_of_lt hip
    simp [this]
  · rw [if_neg h1]
    have h2 : ¬ (i = q ∧ p = j) := by
      rintro ⟨rfl, rfl⟩; exact absurd (hip.trans hjq) (lt_irrefl _)
    by_cases ha : i = j <;> by_cases hb : p = q <;> by_cases hc : i = q <;> by_cases hd : p = j <;>
      simp_all

/-- the second compound matrix of U -/
def s19cC {k : ℕ} (U : Matrix (Fin k) (Fin k) ℝ) : Matrix (Pairs k) (Pairs k) ℝ :=
  Matrix.of fun s t => U s.1.1 t.1.1 * U s.1.2 t.1.2 - U s.1.1 t.1.2 * U s.1.2 t.1.1

theorem OMA.solution : type_of% @OMA.S_mo_309159.main := by
  intro k Y hY
  set U : Matrix (Fin k) (Fin k) ℝ := (hY.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) with hU
  set d := hY.eigenvalues
  have hsym : ∀ a b, Y a b = Y b a := fun a b => by
    have := hY.apply b a; simpa using this
  have hspec := hY.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, ← hU] at hspec
  have hYe : ∀ i j, ∑ a, U i a * U j a * d a = Y i j := by
    intro i j
    conv_rhs => rw [hspec]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.star_apply, star_trivial, Function.comp_apply]
    exact Finset.sum_congr rfl fun a _ => by simp [d]; ring
  have hO : ∀ i j, ∑ a, U i a * U j a = if i = j then 1 else 0 := by
    intro i j
    have h := congrArg (fun A => A i j) (Unitary.coe_mul_star_self hY.eigenvectorUnitary)
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  set C := s19cC U with hC
  set D : Matrix (Pairs k) (Pairs k) ℝ := diagonal (fun t => d t.1.1 + d t.1.2) with hD
  have hCC : C * Cᵀ = 1 := by
    ext s t
    obtain ⟨⟨i, p⟩, hip⟩ := s
    obtain ⟨⟨j, q⟩, hjq⟩ := t
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hC, s19cC, Matrix.of_apply]
    rw [s19c_pairs (fun a b => (U i a * U p b - U i b * U p a) * (U j a * U q b - U j b * U q a))
      (fun a b => by ring) (fun a => by ring)]
    have e : ∑ a, ∑ b, (U i a * U p b - U i b * U p a) * (U j a * U q b - U j b * U q a) =
        (∑ a, U i a * U j a) * (∑ b, U p b * U q b) - (∑ a, U i a * U q a) * (∑ b, U p b * U j b) -
        (∑ a, U p a * U j a) * (∑ b, U i b * U q b) + (∑ a, U p a * U q a) * (∑ b, U i b * U j b) := by
      simp only [Finset.sum_mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [e]
    simp only [hO]
    rw [Matrix.one_apply, ← s19c_one i p j q hip hjq]
    ring
  have hM : M Y = C * D * Cᵀ := by
    ext s t
    obtain ⟨⟨i, p⟩, hip⟩ := s
    obtain ⟨⟨j, q⟩, hjq⟩ := t
    rw [show M Y ⟨(i, p), hip⟩ ⟨(j, q), hjq⟩ = entry Y i p j q from rfl]
    rw [s19c_entry Y hsym i p j q hip hjq]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, hC, hD, s19cC, Matrix.of_apply]
    rw [s19c_pairs (fun a b => (U i a * U p b - U i b * U p a) * (d a + d b) *
      (U j a * U q b - U j b * U q a)) (fun a b => by ring) (fun a => by ring)]
    have e : ∑ a, ∑ b, (U i a * U p b - U i b * U p a) * (d a + d b) *
        (U j a * U q b - U j b * U q a) =
        (∑ a, U i a * U j a * d a) * (∑ b, U p b * U q b) +
        (∑ a, U i a * U j a) * (∑ b, U p b * U q b * d b) -
        (∑ a, U i a * U q a * d a) * (∑ b, U p b * U j b) -
        (∑ a, U i a * U q a) * (∑ b, U p b * U j b * d b) -
        (∑ a, U p a * U j a * d a) * (∑ b, U i b * U q b) -
        (∑ a, U p a * U j a) * (∑ b, U i b * U q b * d b) +
        (∑ a, U p a * U q a * d a) * (∑ b, U i b * U j b) +
        (∑ a, U p a * U q a) * (∑ b, U i b * U j b * d b) := by
      simp only [Finset.sum_mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [e]
    simp only [hYe, hO]
    ring
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hD, Matrix.det_diagonal]
  have h1 : C.det * C.det = 1 := by
    have := congrArg Matrix.det hCC
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  calc C.det * (∏ t : Pairs k, (d t.1.1 + d t.1.2)) * C.det
      = (C.det * C.det) * ∏ t : Pairs k, (d t.1.1 + d t.1.2) := by ring
    _ = _ := by rw [h1, one_mul]
