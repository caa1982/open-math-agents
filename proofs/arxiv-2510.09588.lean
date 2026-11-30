import OMAStatements.S_arxiv_2510_09588
import Mathlib

open OMA.S_arxiv_2510_09588

namespace OMA.S18_2510
open OMA.S_arxiv_2510_09588 Filter Topology

lemma key (k : ℕ) : inv (k + 2) = (3 ^ (k + 2), 3 ^ k + 2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k + 1 + 2 = k + 3 by omega, inv, ih]
    simp only [tripleCover, Prod.mk.injEq]
    constructor <;> ring

lemma lim : Tendsto (fun n : ℕ => ((inv n).1 : ℝ) / ((inv n).2 : ℝ)) atTop (𝓝 9) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 2]
  have he : ∀ k : ℕ, ((inv (k + 2)).1 : ℝ) / ((inv (k + 2)).2 : ℝ) =
      9 / (1 + 2 * (1 / 3 : ℝ) ^ k) := by
    intro k
    rw [key]
    push_cast
    have h3 : (0 : ℝ) < 3 ^ k := by positivity
    rw [div_pow, one_pow]
    field_simp
    ring
  simp only [he]
  have h0 : Tendsto (fun k : ℕ => (1 / 3 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 : Tendsto (fun k : ℕ => 1 + 2 * (1 / 3 : ℝ) ^ k) atTop (𝓝 (1 + 2 * 0)) :=
    tendsto_const_nhds.add (h0.const_mul 2)
  have := (tendsto_const_nhds (x := (9 : ℝ))).div h1 (by norm_num)
  norm_num at this
  exact this

end OMA.S18_2510

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_09588.main := by
  refine ⟨?_, OMA.S18_2510.lim⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [invS, OMA.S18_2510.key, tripleCover, show k + 2 - 2 = k by omega,
    show k + 2 - 1 = k + 1 by omega]
  refine ⟨trivial, trivial, by ring, by ring, by ring⟩
