import OMAStatements.S_arxiv_2005_07736
import Mathlib

open OMA.S_arxiv_2005_07736

def Mx (a b c : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, a, 0, 0; 0, 1, 0, 0; 5 * a, 5 * a + 5 * b, 1, 0; -5 * b, -5 * a - 5 * b - 5 * c, -a, 1]

def My (a : ℤ) : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, 1, 0, a; 0, 0, 1, 0; 0, 0, 0, 1]

lemma pw0 (n : ℕ) : M0 ^ n = Mx n (n.choose 2) (n.choose 3) := by
  induction n with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [Mx]
  | succ n ih =>
    rw [pow_succ, ih, Nat.choose_succ_succ', Nat.choose_succ_succ', Nat.choose_one_right]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Mx, M0, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma pw1 (n : ℕ) : M1 ^ n = My n := by
  induction n with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [My]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [My, M1, Matrix.mul_apply, Fin.sum_univ_four, add_comm]

lemma mapx {R : Type} [CommRing R] (a b c : ℕ) (ha : (a : R) = 0) (hb : (b : R) = 0) (hc : (c : R) = 0) :
    (Mx a b c).map (Int.cast : ℤ → R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Mx, ha, hb, hc]

lemma mapy {R : Type} [CommRing R] (a : ℕ) (ha : (a : R) = 0) :
    (My a).map (Int.cast : ℤ → R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [My, ha]

lemma cz (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) (hkp : k < p) : ((p.choose k : ℕ) : ZMod p) = 0 :=
  (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_self hk hkp)

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07736.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp h2 h3
    have h5 : 3 < p := by
      have := hp.two_le
      omega
    rw [pw0]
    exact mapx _ _ _ (ZMod.natCast_self p) (cz p 2 hp (by norm_num) (by omega))
      (cz p 3 hp (by norm_num) (by omega))
  · rw [pw0]
    exact mapx _ _ _ (by decide) (by decide) (by decide)
  · rw [pw0]
    exact mapx _ _ _ (by decide) (by decide) (by decide)
  · intro p hp
    rw [pw1]
    exact mapy _ (ZMod.natCast_self p)
