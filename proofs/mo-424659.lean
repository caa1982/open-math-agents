import OMAStatements.S_mo_424659
import Mathlib

open OMA.S_mo_424659

open Filter Topology

namespace HV19mo424659

lemma closed (a q F D : ℝ) (r : ℕ → ℝ) (ha : a ≠ 1) (hF : F = a * (q - 2) / (a - 1))
    (hD : D = r 0 - F) (hr : ∀ k, r (k + 1) = a * (r k + 2 - q)) :
    ∀ k, r k = F + a ^ k * D := by
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  intro k
  induction k with
  | zero => rw [hD]; ring
  | succ k ih =>
    rw [hr k, ih, hF]
    field_simp
    ring

lemma geom (a : ℝ) (ha : a ≠ 1) (k : ℕ) :
    (∑ i ∈ Finset.range k, a ^ (i + 1)) = a * (a ^ k - 1) / (a - 1) := by
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  rw [eq_div_iff ha1]
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring

lemma lim_core (a F D c e : ℝ) (ha : 1 < a) (hD : 0 < D) :
    Tendsto (fun k : ℕ => (c - e * (a⁻¹) ^ k) / (F * (a⁻¹) ^ k + D)) atTop (𝓝 (c / D)) := by
  have h0 : Tendsto (fun k : ℕ => (a⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ha)
  have hn : Tendsto (fun k : ℕ => c - e * (a⁻¹) ^ k) atTop (𝓝 (c - e * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul h0)
  have hd : Tendsto (fun k : ℕ => F * (a⁻¹) ^ k + D) atTop (𝓝 (F * 0 + D)) :=
    (tendsto_const_nhds.mul h0).add tendsto_const_nhds
  have := hn.div hd (by simp; exact hD.ne')
  simp only [mul_zero, sub_zero, zero_add] at this
  exact this

end HV19mo424659

open HV19mo424659 in
theorem OMA.solution : type_of% @OMA.S_mo_424659.main := by
  intro N hN S a γ p q h1 h2 h3 h4 h5 h6 r hr0 hr F D
  have hN' : (2 : ℝ) < N := by exact_mod_cast hN
  have hS : 2 < S := by
    show 2 < 2 * (N : ℝ) / ((N : ℝ) - 2)
    rw [lt_div_iff₀ (by linarith)]; linarith
  have ha : 1 < a := by show 1 < S / 2; linarith
  have ha0 : 0 < a := by linarith
  have hqS : q < S := lt_of_lt_of_le h6 (min_le_right _ _)
  have hFpos : 0 < F := by
    show 0 < a * (q - 2) / (a - 1)
    apply div_pos _ (by linarith)
    apply mul_pos ha0; linarith
  have hDpos : 0 < D := by
    show 0 < S - a * (q - 2) / (a - 1)
    have : a * (q - 2) / (a - 1) < S := by
      rw [div_lt_iff₀ (by linarith)]
      show S / 2 * (q - 2) < S * (S / 2 - 1)
      nlinarith
    linarith
  have hcl := closed a q F D r ha.ne' rfl (by rw [hr0]) hr
  have ha1 : a - 1 ≠ 0 := by linarith
  have hden : ∀ k : ℕ, F + a ^ k * D ≠ 0 := fun k => by positivity
  have hden' : ∀ k : ℕ, F * (a⁻¹) ^ k + D ≠ 0 := fun k => by positivity
  have hak : ∀ k : ℕ, a ^ k ≠ 0 := fun k => by positivity
  refine ⟨hDpos, geom a ha.ne', ?_, ?_⟩
  · have e : ∀ k : ℕ, (∑ i ∈ Finset.range k, a ^ (i + 1)) / r k =
        (a / (a - 1) - a / (a - 1) * (a⁻¹) ^ k) / (F * (a⁻¹) ^ k + D) := by
      intro k
      have := hden k
      rw [geom a ha.ne', hcl k, inv_pow]
      field_simp
    simp_rw [e]
    have := lim_core a F D (a / (a - 1)) (a / (a - 1)) ha hDpos
    rw [← div_div]
    exact this
  · have e : ∀ k : ℕ, a ^ k * r 0 / r k = (S - 0 * (a⁻¹) ^ k) / (F * (a⁻¹) ^ k + D) := by
      intro k
      have := hden k
      rw [hcl k, hr0, inv_pow]
      field_simp
      ring
    simp_rw [e]
    exact lim_core a F D S 0 ha hDpos
