import OMAStatements.S_mo_506535
import Mathlib

open OMA.S_mo_506535

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_506535.main := by
  intro n m U f a hU ha hpart hcont
  set P : Fin n → (Fin n → ℝ) → (Fin m → ℝ) :=
    fun i x => deriv (fun t : ℝ => f (Function.update x i t)) (x i) with hP
  have hder : ∀ (x : Fin n → ℝ) (i : Fin n) (t : ℝ), Function.update x i t ∈ U →
      HasDerivAt (fun s : ℝ => f (Function.update x i s)) (P i (Function.update x i t)) t := by
    intro x i t hxU
    have h := (hpart _ hxU i).hasDerivAt
    simp only [Function.update_idem, Function.update_self] at h
    have e : P i (Function.update x i t) = deriv (fun s => f (Function.update x i s)) t := by
      simp only [hP, Function.update_idem, Function.update_self]
    rw [e]; exact h
  let L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ∑ i : Fin n, (ContinuousLinearMap.proj i).smulRight (P i a)
  have hL : ∀ h, L h = ∑ i : Fin n, h i • P i a := by
    intro h; simp [L]
  refine ⟨L, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set ε : ℝ := c / (n + 1) with hε
  have hεpos : 0 < ε := by positivity
  have hev : ∀ᶠ x in 𝓝 a, x ∈ U ∧ ∀ i, ‖P i x - P i a‖ ≤ ε := by
    have hUe : ∀ᶠ x in 𝓝 a, x ∈ U := hU.mem_nhds ha
    refine hUe.and (eventually_all.2 fun i => ?_)
    have := (hcont i).eventually (Metric.closedBall_mem_nhds (P i a) hεpos)
    exact this.mono fun x hx => by rw [dist_eq_norm] at hx; exact hx
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun {h} hh => ?_⟩
  rw [dist_zero_right] at hh
  let p : ℕ → Fin n → ℝ := fun k j => if (j : ℕ) < k then a j + h j else a j
  have p0 : p 0 = a := by funext j; simp [p]
  have pn : p n = a + h := by funext j; simp [p, j.isLt]
  have pnear : ∀ k (i : Fin n) (t : ℝ), |t - a i| ≤ ‖h‖ →
      dist (Function.update (p k) i t) a < δ := by
    intro k i t ht
    refine lt_of_le_of_lt ?_ hh
    rw [dist_pi_le_iff (norm_nonneg h)]
    intro j
    rw [Real.dist_eq]
    by_cases hj : j = i
    · subst hj; simpa using ht
    · rw [Function.update_of_ne hj]
      simp only [p]
      split_ifs
      · simp only [add_sub_cancel_left]; exact norm_le_pi_norm h j
      · simp
  have hterm : ∀ k (hk : k < n), ‖f (p (k + 1)) - f (p k) - h ⟨k, hk⟩ • P ⟨k, hk⟩ a‖ ≤ ε * ‖h‖ := by
    intro k hk
    set i : Fin n := ⟨k, hk⟩
    have e1 : p (k + 1) = Function.update (p k) i (a i + h i) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [p, i]
      · rw [Function.update_of_ne hj]
        have : (j : ℕ) ≠ k := fun h' => hj (Fin.ext h')
        simp only [p]
        split_ifs <;> first | rfl | omega
    have e2 : p k = Function.update (p k) i (a i) := by
      have : p k i = a i := by simp [p, i]
      rw [← this, Function.update_eq_self]
    let ψ : ℝ → (Fin m → ℝ) := fun t => f (Function.update (p k) i t) - t • P i a
    have hseg : ∀ t ∈ Set.uIcc (a i) (a i + h i), |t - a i| ≤ ‖h‖ := by
      intro t ht
      have h1 : |t - a i| ≤ |h i| := by
        rcases Set.mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      exact h1.trans (by simpa using norm_le_pi_norm h i)
    have hψ : ∀ t ∈ Set.uIcc (a i) (a i + h i),
        HasDerivWithinAt ψ (P i (Function.update (p k) i t) - P i a) (Set.uIcc (a i) (a i + h i)) t := by
      intro t ht
      have hin := hball (pnear k i t (hseg t ht))
      have := (hder (p k) i t hin.1).sub ((hasDerivAt_id t).smul_const (P i a))
      simp only [id, one_smul] at this
      exact this.hasDerivWithinAt
    have hbd : ∀ t ∈ Set.uIcc (a i) (a i + h i), ‖P i (Function.update (p k) i t) - P i a‖ ≤ ε := by
      intro t ht
      exact (hball (pnear k i t (hseg t ht))).2 i
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hψ hbd (convex_uIcc _ _)
      Set.left_mem_uIcc Set.right_mem_uIcc
    have hval : ψ (a i + h i) - ψ (a i) = f (p (k + 1)) - f (p k) - h i • P i a := by
      simp only [ψ]
      rw [e1, ← e2]
      rw [add_smul]; abel
    rw [hval] at hmv
    refine hmv.trans ?_
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm h i) hεpos.le
  have htel : f (a + h) - f a = ∑ k ∈ Finset.range n, (f (p (k + 1)) - f (p k)) := by
    rw [Finset.sum_range_sub (fun k => f (p k)), pn, p0]
  have hLr : L h = ∑ k ∈ Finset.range n, (if hk : k < n then h ⟨k, hk⟩ • P ⟨k, hk⟩ a else 0) := by
    rw [hL, ← Fin.sum_univ_eq_sum_range (fun k => if hk : k < n then h ⟨k, hk⟩ • P ⟨k, hk⟩ a else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.isLt]
  rw [htel, hLr, ← Finset.sum_sub_distrib]
  calc ‖∑ k ∈ Finset.range n, (f (p (k + 1)) - f (p k) -
          (if hk : k < n then h ⟨k, hk⟩ • P ⟨k, hk⟩ a else 0))‖
      ≤ ∑ k ∈ Finset.range n, ‖f (p (k + 1)) - f (p k) -
          (if hk : k < n then h ⟨k, hk⟩ • P ⟨k, hk⟩ a else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, ε * ‖h‖ := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k < n := Finset.mem_range.1 hk
        rw [dif_pos hk']
        exact hterm k hk'
    _ = n * (ε * ‖h‖) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ c * ‖h‖ := by
        rw [hε, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg h)
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
