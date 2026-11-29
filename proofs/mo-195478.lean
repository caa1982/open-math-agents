import OMAStatements.S_mo_195478
import Mathlib

open OMA.S_mo_195478

theorem mo195478_add (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  calc Module.finrank ℝ (LinearMap.range (A.mulVecLin + B.mulVecLin))
      ≤ Module.finrank ℝ (LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin :
          Submodule ℝ (Fin n → ℝ)) := Submodule.finrank_mono (LinearMap.range_add_le _ _)
    _ ≤ _ := Submodule.finrank_add_le_finrank_add_finrank _ _

theorem mo195478_pos (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (h : A ≠ 0) : 1 ≤ A.rank := by
  by_contra h0
  have h1 : A.rank = 0 := by omega
  unfold Matrix.rank at h1
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h1
  apply h
  ext i j
  have := congrArg (fun f => f (Pi.single j 1) i) h1
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using this

theorem mo195478_one (n : ℕ) (u v : Fin n → ℝ) (h : Matrix.vecMulVec u v ≠ 0) :
    (Matrix.vecMulVec u v).rank = 1 :=
  le_antisymm (Matrix.rank_vecMulVec_le u v) (mo195478_pos n _ h)

theorem mo195478_det (A : Matrix (Fin 2) (Fin 2) ℝ) (h : A.det ≠ 0) : A.rank = 2 := by
  rw [Matrix.rank_of_isUnit A ((Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 h))]
  simp

theorem mo195478_det1 (A : Matrix (Fin 1) (Fin 1) ℝ) (h : A.det ≠ 0) : A.rank = 1 := by
  rw [Matrix.rank_of_isUnit A ((Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 h))]
  simp

theorem mo195478_E : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.vecMulVec ![1, 0] ![1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec]

theorem mo195478_J : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.vecMulVec ![1, 1] ![1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec]

theorem mo195478_Er : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).rank = 1 := by
  rw [mo195478_E]; apply mo195478_one
  rw [← mo195478_E]; intro h
  have := congrFun (congrFun h 0) 0; simp at this

theorem mo195478_Jr : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).rank = 1 := by
  rw [mo195478_J]; apply mo195478_one
  rw [← mo195478_J]; intro h
  have := congrFun (congrFun h 0) 0; simp at this

theorem mo195478_Mr : (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 :=
  mo195478_det _ (by simp [Matrix.det_fin_two])

theorem OMA.solution : type_of% @OMA.S_mo_195478.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n M W _ _ hW
    have h1 := mo195478_add n M W
    have h2 := mo195478_add n (M + W) (-W)
    have h3 := mo195478_add n M (-W)
    have h4 := mo195478_add n (M - W) W
    have hn : (-W).rank = W.rank := by
      rw [show -W = (-1 : ℝ) • W by simp]
      exact Matrix.rank_smul_of_mem_nonZeroDivisors W (by simp)
    rw [add_neg_cancel_right] at h2
    rw [sub_add_cancel] at h4
    rw [← sub_eq_add_neg] at h3
    refine ⟨fun _ => ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩
  · refine ⟨1, 0, !![1], ?_, ?_, ?_, ?_, ?_⟩
    · intro i j; simp
    · intro i j; fin_cases i; fin_cases j; simp
    · exact mo195478_det1 _ (by simp)
    · intro i j; fin_cases i; fin_cases j; simp
    · rw [zero_add, Matrix.rank_zero, mo195478_det1 _ (by simp)]
  · refine ⟨2, !![0, 1; 1, 1], !![1, 0; 0, 0], ?_, ?_, mo195478_Er, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp
    · intro i j; fin_cases i <;> fin_cases j <;> simp
    · intro i j; fin_cases i <;> fin_cases j <;> simp
    · have : (!![0, 1; 1, 1] + !![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1; 1, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [this, mo195478_Jr, mo195478_Mr]
  · refine ⟨2, !![1, 1; 1, 1], !![1, 0; 0, 0], ?_, ?_, mo195478_Er, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp
    · intro i j; fin_cases i <;> fin_cases j <;> simp
    · intro i j; fin_cases i <;> fin_cases j <;> simp
    · have : (!![1, 1; 1, 1] - !![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; 1, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [this, mo195478_Jr, mo195478_Mr]
  · refine ⟨1, !![1], !![1], ?_, ?_, ?_, ?_, ?_⟩
    · intro i j; fin_cases i; fin_cases j; simp
    · intro i j; fin_cases i; fin_cases j; simp
    · exact mo195478_det1 _ (by simp)
    · intro i j; simp
    · rw [sub_self, Matrix.rank_zero, mo195478_det1 _ (by simp)]
