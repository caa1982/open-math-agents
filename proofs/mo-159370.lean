import OMAStatements.S_mo_159370
import Mathlib

open OMA.S_mo_159370

/-! Disproof. The asker's guess fails because the O-order on sequences tending to infinity is
not total, while the lexicographic order on functions from a well-ordered index type to the reals
is a linear order. The counterexample is the generic one: a(n) = n for even n and n^2 for odd n,
b(n) = n^2 for even n and n for odd n; neither is O of the other. -/

lemma notO (f g : ℕ → ℕ) (k : ℕ) (hf : ∀ m, f (2 * m + k) = (2 * m + k) ^ 2)
    (hg : ∀ m, g (2 * m + k) = 2 * m + k) :
    ¬ (fun n => (f n : ℝ)) =O[Filter.atTop] (fun n => (g n : ℝ)) := by
  intro h
  obtain ⟨c, hc⟩ := h.bound
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hc
  have h1 := hN (2 * (N + ⌈c⌉₊ + 1) + k) (by omega)
  rw [hf, hg] at h1
  simp only [Real.norm_eq_abs, Nat.abs_cast] at h1
  push_cast at h1
  have hce := Nat.le_ceil c
  have hpos : (0 : ℝ) < 2 * ((N : ℝ) + ⌈c⌉₊ + 1) + k := by positivity
  have hm : c < 2 * ((N : ℝ) + ⌈c⌉₊ + 1) + k := by
    have : (0 : ℝ) ≤ N := by positivity
    have : (0 : ℝ) ≤ k := by positivity
    linarith
  nlinarith [mul_lt_mul_of_pos_right hm hpos]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159370.main) := by
  rintro ⟨ι, _, _, φ, -, hφ⟩
  have ta : Filter.Tendsto (fun n : ℕ => if n % 2 = 0 then n else n ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => by split_ifs <;> simp [Nat.le_self_pow]) Filter.tendsto_id
  have tb : Filter.Tendsto (fun n : ℕ => if n % 2 = 0 then n ^ 2 else n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => by split_ifs <;> simp [Nat.le_self_pow]) Filter.tendsto_id
  let a : Seq := ⟨_, ta⟩
  let b : Seq := ⟨_, tb⟩
  rcases le_total (φ a) (φ b) with h | h
  · exact notO (fun n => if n % 2 = 0 then n else n ^ 2) (fun n => if n % 2 = 0 then n ^ 2 else n) 1
      (fun m => if_neg (by omega)) (fun m => if_neg (by omega)) ((hφ a b).2 h)
  · exact notO (fun n => if n % 2 = 0 then n ^ 2 else n) (fun n => if n % 2 = 0 then n else n ^ 2) 0
      (fun m => if_pos (by omega)) (fun m => if_pos (by omega)) ((hφ b a).2 h)
