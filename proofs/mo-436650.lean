import OMAStatements.S_mo_436650
import Mathlib

open OMA.S_mo_436650

namespace OMA.S14J

open OMA.S_mo_436650 Filter Topology

noncomputable def g (x : ℝ) : ℝ := if x ≤ 0 then x else if x < 1 then 1 + x else x - 1

noncomputable def f (x _y : ℝ) : ℝ := g x

theorem onto : ∀ t, ∃ x y, f x y = t := by
  intro t
  by_cases ht : t ≤ 0
  · exact ⟨t, 0, by simp [f, g, ht]⟩
  · refine ⟨t + 1, 0, ?_⟩
    have h1 : ¬ (t + 1 ≤ 0) := by linarith
    have h2 : ¬ (t + 1 < 1) := by linarith
    simp [f, g, h1, h2]

theorem emb : IsEmbedding ((↑) : ℝ → Line) := OnePoint.isOpenEmbedding_coe.isEmbedding

theorem tcoe {u : ℕ → ℝ} {a : ℝ} :
    Tendsto (fun n => (u n : Line)) atTop (𝓝 (a : Line)) ↔ Tendsto u atTop (𝓝 a) :=
  (emb.tendsto_nhds_iff).symm

theorem hT1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem hT1n : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
  have := hT1.neg
  rwa [neg_zero] at this

theorem mem0 : ((0 : ℝ) : Line) ∈ extend f {((0 : ℝ) : Line)} {((0 : ℝ) : Line)} := by
  refine ⟨_, rfl, _, rfl, fun n : ℕ => -(1 / ((n : ℝ) + 1)), fun _ => 0, ?_, ?_, ?_⟩
  · rw [tcoe]
    exact hT1n
  · exact tendsto_const_nhds
  · rw [tcoe]
    have : (fun n : ℕ => f (-(1 / ((n : ℝ) + 1))) 0) = fun n : ℕ => -(1 / ((n : ℝ) + 1)) := by
      funext n
      have : -(1 / ((n : ℝ) + 1)) ≤ 0 := by
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      simp only [f, g, if_pos this]
    rw [this]
    exact hT1n

theorem mem1 : ((1 : ℝ) : Line) ∈ extend f {((0 : ℝ) : Line)} {((0 : ℝ) : Line)} := by
  have hu : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have := hT1.comp (tendsto_add_atTop_nat 1)
    refine this.congr (fun n => ?_)
    simp only [Function.comp, Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨_, rfl, _, rfl, fun n : ℕ => 1 / ((n : ℝ) + 2), fun _ => 0, ?_, ?_, ?_⟩
  · rw [tcoe]; exact hu
  · exact tendsto_const_nhds
  · rw [tcoe]
    have : (fun n : ℕ => f (1 / ((n : ℝ) + 2)) 0) = fun n : ℕ => 1 + 1 / ((n : ℝ) + 2) := by
      funext n
      have h1 : ¬ (1 / ((n : ℝ) + 2) ≤ 0) := by
        have : 0 < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      have h2 : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        have := n.cast_nonneg (α := ℝ)
        linarith
      simp only [f, g, if_neg h1, if_pos h2]
    rw [this]
    simpa using hu.const_add 1

theorem not5 : ((5 : ℝ) : Line) ∉ extend f {((0 : ℝ) : Line)} {((0 : ℝ) : Line)} := by
  rintro ⟨a, ha, b, hb, u, v, hu, _, hz⟩
  rw [Set.mem_singleton_iff] at ha
  subst ha
  rw [tcoe] at hu
  have hz' : Tendsto (fun n => f (u n) (v n)) atTop (𝓝 5) := tcoe.mp hz
  have hev : ∀ᶠ n in atTop, f (u n) (v n) ≤ 3 / 2 := by
    have := hu.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [this] with n hn
    simp only [f, g]
    split_ifs with h1 h2 <;> linarith
  have := le_of_tendsto hz' hev
  norm_num at this

end OMA.S14J

open OMA.S14J in
theorem OMA.solution : type_of% @OMA.S_mo_436650.main := by
  intro h
  have hN : Number (extend f {((0 : ℝ) : Line)} {((0 : ℝ) : Line)}) :=
    Number.apply f onto (Number.point _) (Number.point _)
  have hns : ¬ ∃ a : Line, extend f {((0 : ℝ) : Line)} {((0 : ℝ) : Line)} = {a} := by
    rintro ⟨a, ha⟩
    have h0 := mem0
    have h1 := mem1
    rw [ha, Set.mem_singleton_iff] at h0 h1
    have : ((0 : ℝ) : Line) = ((1 : ℝ) : Line) := h0.trans h1.symm
    have := OnePoint.coe_injective this
    norm_num at this
  have hmem : extend f {((0 : ℝ) : Line)} {((0 : ℝ) : Line)} ∈
      {X : Set Line | Number X ∧ ¬ ∃ a : Line, X = {a}} := ⟨hN, hns⟩
  rw [h, Set.mem_singleton_iff] at hmem
  have := not5
  rw [hmem] at this
  exact this (Set.mem_univ _)
