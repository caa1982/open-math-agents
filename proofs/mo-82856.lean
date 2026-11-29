import OMAStatements.S_mo_82856
import Mathlib

open OMA.S_mo_82856

open Finset

/-- The even points of `𝔽₂⁴` having at least two ones. -/
def mo82856C : Finset (Fin 4 → Bool) :=
  {x | Even (wt x) ∧ 2 ≤ wt x}

/-- There are `7` such centers, but fewer than `7` points are covered four times. -/
lemma mo82856_facts : #mo82856C = 7 ∧ kcov 4 mo82856C < 7 := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82856.main) := by
  intro h
  have hC : ∀ c ∈ mo82856C, Even (wt c) := by
    intro c hc
    simp only [mo82856C, mem_filter] at hc
    exact hc.2.1
  have := h 4 4 (by norm_num) (by norm_num) mo82856C hC
    (by rw [mo82856_facts.1]; norm_num)
  have h2 := mo82856_facts
  omega
