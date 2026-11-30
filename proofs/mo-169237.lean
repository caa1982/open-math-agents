import OMAStatements.S_mo_169237
import Mathlib

open OMA.S_mo_169237

theorem OMA.solution : type_of% @OMA.S_mo_169237.main := by
  have hopen : IsOpen cube := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  refine ⟨fun z hz => ⟨?_, by simp [edge], by simp [edge], fun w hw => ?_⟩, ?_, ?_⟩
  · rw [frontier, hopen.interior_eq, cube, closure_pi_set]
    refine ⟨fun i _ => ?_, ?_⟩
    · rw [closure_Ioo (by norm_num)]
      fin_cases i <;> simp [edge] <;> constructor <;> linarith [hz.1, hz.2]
    · intro h
      have := (h 0 (Set.mem_univ _)).2
      simp [edge] at this
  · have h0 := hw 0 (Set.mem_univ _)
    have h1 := hw 1 (Set.mem_univ _)
    exact ⟨h0.2, h1.2⟩
  · intro a b hab
    have := congrFun hab 2
    simpa [edge] using this
  · intro h
    have := congrFun h ![1, 0, 0]
    simp at this
