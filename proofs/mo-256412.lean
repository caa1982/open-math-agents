import OMAStatements.S_mo_256412
import Mathlib

open OMA.S_mo_256412
open Polynomial

/-- the filtration: s-degree at most i and t-degree of the s-free part at most i -/
noncomputable def s19eF (i : ℕ) : Submodule ℚ PlaneRing where
  carrier := {p | p.natDegree ≤ i ∧ (p.coeff 0).natDegree ≤ i}
  add_mem' := by
    rintro p q ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
    refine ⟨(natDegree_add_le p q).trans (max_le hp1 hq1), ?_⟩
    rw [coeff_add]
    exact (natDegree_add_le _ _).trans (max_le hp2 hq2)
  zero_mem' := by simp
  smul_mem' := by
    rintro c p ⟨hp1, hp2⟩
    refine ⟨(natDegree_smul_le c p).trans hp1, ?_⟩
    rw [coeff_smul]
    exact (natDegree_smul_le c _).trans hp2

lemma s19e_part1 : ∀ (K M : Type) [Ring K] [AddCommGroup M] [Module K M]
      (F : ℕ → Submodule K M), Monotone F → (∀ x : M, ∃ i, x ∈ F i) →
      (∀ i, IsNoetherian K (F i)) → ∀ φ : M →ₗ[K] M, ∀ i, ∃ j,
        ∀ m ∈ F i, (∃ x, φ x = m) → ∃ x ∈ F j, φ x = m := by
  intro K M _ _ _ F hmono hex hnoeth φ i
  set N : Submodule K (F i) := (LinearMap.range φ).comap (F i).subtype with hN
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian N
  have hg : ∀ g ∈ s, ∃ x : M, ∃ k : ℕ, x ∈ F k ∧ φ x = (g : M) := by
    intro g hgs
    have hgN : g ∈ N := hs ▸ Submodule.subset_span hgs
    obtain ⟨x, hx⟩ := hgN
    obtain ⟨k, hk⟩ := hex x
    exact ⟨x, k, hk, hx⟩
  choose! xf kf hxf using hg
  refine ⟨s.sup kf, fun m hm ⟨x, hx⟩ => ?_⟩
  have hle : N ≤ (Submodule.map φ (F (s.sup kf))).comap (F i).subtype := by
    rw [← hs, Submodule.span_le]
    intro g hgs
    obtain ⟨h1, h2⟩ := hxf g hgs
    exact ⟨xf g, hmono (Finset.le_sup hgs) h1, h2⟩
  have hmN : (⟨m, hm⟩ : F i) ∈ N := ⟨x, hx⟩
  obtain ⟨y, hy, hφ⟩ := hle hmN
  exact ⟨y, hy, hφ⟩

theorem OMA.solution : type_of% @OMA.S_mo_256412.main := by
  refine ⟨s19e_part1, inferInstance, inferInstance, s19eF, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij p hp
    exact ⟨hp.1.trans hij, hp.2.trans hij⟩
  · intro x
    exact ⟨max x.natDegree (x.coeff 0).natDegree, le_max_left _ _, le_max_right _ _⟩
  · intro x
    constructor
    · rintro ⟨h1, h2⟩
      have hx := eq_C_of_natDegree_le_zero h1
      have hc := eq_C_of_natDegree_le_zero h2
      refine ⟨(x.coeff 0).coeff 0, ?_⟩
      conv_lhs => rw [hx, hc]
    · rintro ⟨c, rfl⟩
      exact ⟨by simp, by simp⟩
  · intro i j x hx y hy
    refine ⟨(natDegree_mul_le).trans (add_le_add hx.1 hy.1), ?_⟩
    rw [mul_coeff_zero]
    exact (natDegree_mul_le).trans (add_le_add hx.2 hy.2)
  · intro j
    refine ⟨X * C (X ^ (j + 1)), ⟨?_, ?_⟩, ⟨C (X ^ (j + 1)), rfl⟩, fun x hx he => ?_⟩
    · exact (natDegree_mul_le).trans (by simp)
    · simp
    · have e : x = C (X ^ (j + 1)) := mul_left_cancel₀ X_ne_zero he
      have := hx.2
      rw [e, coeff_C_zero, natDegree_X_pow] at this
      omega
