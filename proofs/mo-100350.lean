import OMAStatements.S_mo_100350
import Mathlib

open OMA.S_mo_100350

namespace HV26mo100350

variable {K : Type*} [Field K]

lemma dot_update {n : ℕ} (a x : Fin n → K) (j : Fin n) (v : K) :
    dot a (Function.update x j v) = dot a x + a j * (v - x j) := by
  have h : dot a (Function.update x j v) - dot a x = a j * (v - x j) := by
    simp only [dot, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Function.update_of_ne hk]
    · simp
  linear_combination h

lemma dot_lower {m n : ℕ} (A : Fin (m + 1) → Fin n → K) (j : Fin n) (i : Fin m) (x : Fin n → K) :
    dot (lowerRows A j i) x = dot (A i.succ) x - (A i.succ j / A 0 j) * dot (A 0) x := by
  simp only [dot, lowerRows, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

lemma spec [DecidableEq K] : ∀ (m n : ℕ) (A : Fin m → Fin n → K) (b : Fin m → K),
    (∀ x, solve n m A b = some x → ∀ i, dot (A i) x = b i) ∧
    (solve n m A b = none → ¬ ∃ x, ∀ i, dot (A i) x = b i) := by
  intro m
  induction m with
  | zero =>
    intro n A b
    refine ⟨fun x _ i => i.elim0, fun h => ?_⟩
    simp [solve] at h
  | succ m ih =>
    intro n A b
    rcases hf : (List.finRange n).find? (fun j => decide (A 0 j ≠ 0)) with _ | j
    · have hz : ∀ j, A 0 j = 0 := by
        intro j
        have := List.find?_eq_none.mp hf j (List.mem_finRange j)
        simpa using this
      have h0 : ∀ x, dot (A 0) x = 0 := by
        intro x
        simp [dot, hz]
      by_cases hb : b 0 = 0
      · have hs : solve n (m + 1) A b = solve n m (fun i => A i.succ) (fun i => b i.succ) := by
          rw [solve, hf]
          simp [hb]
        rw [hs]
        obtain ⟨ih1, ih2⟩ := ih n (fun i => A i.succ) (fun i => b i.succ)
        refine ⟨fun x hx i => ?_, fun h => ?_⟩
        · refine Fin.cases ?_ (fun i => ?_) i
          · rw [h0, hb]
          · exact ih1 x hx i
        · rintro ⟨y, hy⟩
          exact ih2 h ⟨y, fun i => hy i.succ⟩
      · have hs : solve n (m + 1) A b = none := by
          rw [solve, hf]
          simp [hb]
        rw [hs]
        refine ⟨fun x hx => by simp at hx, fun _ => ?_⟩
        rintro ⟨y, hy⟩
        exact hb ((hy 0).symm.trans (h0 y))
    · have hj : A 0 j ≠ 0 := by
        have := List.find?_some hf
        simpa using this
      have hs : solve n (m + 1) A b = (solve n m (lowerRows A j) (lowerRhs A b j)).map
          (fun x => Function.update x j (x j + (b 0 - dot (A 0) x) / A 0 j)) := by
        have e : (Vector.ofFn (lowerRhs A b j)).get = lowerRhs A b j :=
          funext (fun i => Vector.get_ofFn _ _)
        rw [solve, hf]
        simp only [Vector.get_ofFn]
        rw [e]
        congr 1
        funext x
        funext k
        simp [Vector.get_ofFn]
      rw [hs]
      obtain ⟨ih1, ih2⟩ := ih n (lowerRows A j) (lowerRhs A b j)
      refine ⟨fun x hx => ?_, fun h => ?_⟩
      · rcases ho : solve n m (lowerRows A j) (lowerRhs A b j) with _ | y
        · rw [ho] at hx
          simp at hx
        · rw [ho] at hx
          simp only [Option.map_some, Option.some.injEq] at hx
          subst hx
          have hy := ih1 y ho
          intro i
          rw [dot_update]
          refine Fin.cases ?_ (fun i => ?_) i
          · field_simp
            ring
          · have hi := hy i
            rw [dot_lower] at hi
            simp only [lowerRhs] at hi
            field_simp at hi ⊢
            linear_combination hi
      · rintro ⟨y, hy⟩
        have h' : solve n m (lowerRows A j) (lowerRhs A b j) = none := by
          simpa using h
        apply ih2 h'
        refine ⟨y, fun i => ?_⟩
        rw [dot_lower, hy, hy]
        rfl

end HV26mo100350

open HV26mo100350 in
theorem OMA.solution : type_of% @OMA.S_mo_100350.main := by
  intro K _ _ m n A b
  obtain ⟨h1, h2⟩ := spec m n A b
  rcases h : solve n m A b with _ | x
  · exact h2 h
  · exact h1 x h
