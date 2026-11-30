import OMAStatements.S_mo_378207
import Mathlib

open OMA.S_mo_378207

namespace MO378207P

lemma cost_eq {n m : ℕ} (X : Fin m → Fin n → Bool) (part : Fin m → Bool)
    (c : Bool → Fin n → Bool) : cost X part c =
      ∑ j, (mismatches X part j false (c false j) + mismatches X part j true (c true j)) := by
  unfold cost OMA.S_mo_378207.dist mismatches
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : part i <;> by_cases h2 : X i j = c false j <;> by_cases h3 : X i j = c true j <;>
    simp [h, h2, h3]

lemma part1 {n m : ℕ} (X : Fin m → Fin n → Bool) (part : Fin m → Bool) :
    (∃ c, cost X part c = minorityCost X part) ∧ ∀ c, minorityCost X part ≤ cost X part c := by
  constructor
  · refine ⟨fun b j => if mismatches X part j b false ≤ mismatches X part j b true then false
      else true, ?_⟩
    rw [cost_eq]
    unfold minorityCost
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    · split_ifs with h
      · exact (min_eq_left h).symm
      · exact (min_eq_right (by omega)).symm
    · split_ifs with h
      · exact (min_eq_left h).symm
      · exact (min_eq_right (by omega)).symm
  · intro c
    rw [cost_eq]
    unfold minorityCost
    apply Finset.sum_le_sum
    intro j _
    apply add_le_add
    · cases c false j
      · exact min_le_left _ _
      · exact min_le_right _ _
    · cases c true j
      · exact min_le_left _ _
      · exact min_le_right _ _

def X0 : Fin 5 → Fin 5 → Bool :=
  ![![false, false, false, false, false], ![true, true, false, false, false],
    ![true, false, true, false, false], ![true, false, false, true, false],
    ![false, true, true, false, true]]

def Y0 : Fin 5 → Fin 5 → Bool :=
  ![![false, false, false, false, false], ![true, true, false, false, false],
    ![true, false, true, false, false], ![false, true, true, false, false],
    ![true, false, false, true, true]]

def part0 : Fin 5 → Bool := ![true, true, true, true, false]

def c0 : Bool → Fin 5 → Bool := fun b =>
  if b then ![true, false, false, false, false] else ![false, true, true, false, true]

lemma hX : cost X0 part0 c0 < 5 := by decide

lemma hY : ∀ p : Fin 5 → Bool, 5 ≤ minorityCost Y0 p := by decide

end MO378207P

open MO378207P in
theorem OMA.solution : type_of% @OMA.S_mo_378207.main := by
  refine ⟨fun n m X part => part1 X part, 5, 5, X0, Y0, by decide, by decide, by decide,
    part0, c0, by decide, fun p c => ?_⟩
  exact lt_of_lt_of_le hX ((hY p).trans ((part1 Y0 p).2 c))
