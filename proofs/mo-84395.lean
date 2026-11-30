import OMAStatements.S_mo_84395
import Mathlib

open OMA.S_mo_84395

/-! The 6-vertex real projective plane, built by successive cones: vertex v is coned over its
lower link. Its first integral homology is Z/2: z below is a 1-cycle with 2 z the boundary of the
sum of all ten triangles, and z is not a boundary, by pairing with a mod-2 cocycle w. -/

namespace HV26mo84395

def Lr : ℕ → Finset Face
  | 1 => {{0}}
  | 2 => {{0, 1}}
  | 3 => {{0, 2}, {1}}
  | 4 => {{0, 3}, {1, 2}, {1, 3}}
  | 5 => {{0, 1}, {0, 4}, {1, 3}, {2, 3}, {2, 4}}
  | _ => ∅

def Kx : Finset Face :=
  {∅, {0}, {1}, {2}, {3}, {4}, {5},
   {0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 4},
   {2, 5}, {3, 4}, {3, 5}, {4, 5},
   {0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 1, 5}, {1, 2, 4}, {2, 3, 5}, {1, 3, 4},
   {2, 4, 5}, {1, 3, 5}}

lemma stage_eq : stage Lr 5 = Kx := by decide

def zc (s : Face) : ℤ :=
  if s = {0, 1} then 1 else if s = {0, 5} then -1 else if s = {1, 2} then 1 else
  if s = {1, 3} then 1 else if s = {1, 4} then -1 else if s = {2, 3} then 1 else
  if s = {2, 4} then 1 else if s = {2, 5} then -1 else if s = {3, 4} then 1 else
  if s = {3, 5} then 1 else if s = {4, 5} then 1 else 0

def cc (s : Face) : ℤ := if s.card = 3 then 1 else 0

def wc (s : Face) : ℤ :=
  if s ∈ ({{1, 3}, {1, 4}, {2, 4}, {2, 5}, {3, 5}} : Finset Face) then 1 else 0

def sg (x : ℤ) : ℤ := if x = 1 then 1 else if x = -1 then -1 else 0

lemma bd_eq (K : Finset Face) (c : Face → ℤ) (s : Face) :
    boundary K c s = ∑ t ∈ K, sg (incidence s t) * c t := by
  unfold boundary
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  unfold sg
  by_cases h1 : incidence s t = 1
  · simp [h1]
  · by_cases h2 : incidence s t = -1
    · simp [h2]
    · simp [h1, h2]

lemma cyc : ∀ s ∈ Kx, s.card = 1 → boundary Kx zc s = 0 := by decide

lemma twice : ∀ s ∈ Kx, s.card = 1 + 1 → boundary Kx cc s = (2 : ℕ) * zc s := by decide

lemma coef_even : ∀ t ∈ Kx,
    (2 : ℤ) ∣ ∑ s ∈ Kx.filter (fun s => s.card = 2), wc s * sg (incidence s t) := by decide

lemma pair_odd : ¬ (2 : ℤ) ∣ ∑ s ∈ Kx.filter (fun s => s.card = 2), wc s * zc s := by decide

end HV26mo84395

open HV26mo84395 in
theorem OMA.solution : type_of% @OMA.S_mo_84395.main := by
  intro h
  have h5 := h Lr 5
  rw [stage_eq] at h5
  obtain ⟨b, hb⟩ := h5 1 zc (Or.inr cyc) 2 (by norm_num) ⟨cc, twice⟩
  apply pair_odd
  have e1 : ∑ s ∈ Kx.filter (fun s => s.card = 2), wc s * zc s =
      ∑ s ∈ Kx.filter (fun s => s.card = 2), wc s * boundary Kx b s := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_filter] at hs
    rw [hb s hs.1 hs.2]
  rw [e1]
  simp only [bd_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.dvd_sum
  intro t ht
  have : ∑ s ∈ Kx.filter (fun s => s.card = 2), wc s * (sg (incidence s t) * b t) =
      (∑ s ∈ Kx.filter (fun s => s.card = 2), wc s * sg (incidence s t)) * b t := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [this]
  exact Dvd.dvd.mul_right (coef_even t ht) _
