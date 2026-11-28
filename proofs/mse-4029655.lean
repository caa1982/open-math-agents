import OMAStatements.S_mse_4029655
import Mathlib

open OMA.S_mse_4029655

theorem OMA.solution : type_of% @OMA.S_mse_4029655.main := by
  constructor
  · intro h k v hv i _
    exact h k v hv i
  · intro h k v hv i
    have hinj : Function.Injective (fun j => v j - v i) := by
      intro a b hab
      exact hv (by simpa using hab)
    obtain ⟨t, ht, hl⟩ := h k (fun j => v j - v i) hinj i (by simp)
    refine ⟨t, ht, ?_⟩
    intro j hj
    have := hl j hj
    unfold circDist at this ⊢
    have e : (v i - v i) * t - (v j - v i) * t = v i * t - v j * t := by ring
    rw [e] at this
    exact this
