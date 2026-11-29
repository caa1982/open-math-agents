import OMAStatements.S_mo_481478
import Mathlib

open OMA.S_mo_481478

/-- Entire functions vanishing at all but finitely many integers. -/
def mo481478_I : Ideal entire where
  carrier := {f | {n : ℤ | (f : ℂ → ℂ) n ≠ 0}.Finite}
  add_mem' {f g} hf hg := by
    refine (Set.Finite.union hf hg).subset ?_
    intro n hn
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    apply hn
    show (f : ℂ → ℂ) n + (g : ℂ → ℂ) n = 0
    rw [hc.1, hc.2, add_zero]
  zero_mem' := by
    show {n : ℤ | ((0 : entire) : ℂ → ℂ) n ≠ 0}.Finite
    simp
  smul_mem' c {f} hf := by
    refine hf.subset ?_
    intro n hn hfn
    apply hn
    show (c : ℂ → ℂ) n * (f : ℂ → ℂ) n = 0
    rw [hfn, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_481478.main := by
  refine ⟨mo481478_I, ?_⟩
  rintro ⟨s, hs⟩
  set S : Set ℤ := ⋃ g ∈ (s : Set entire), {n : ℤ | (g : ℂ → ℂ) n ≠ 0} with hSdef
  have hgI : ∀ g ∈ (s : Set entire), g ∈ mo481478_I := fun g hg => hs ▸ Ideal.subset_span hg
  have hS : S.Finite := Set.Finite.biUnion s.finite_toSet (fun g hg => hgI g hg)
  have hsupp : ∀ h ∈ Ideal.span (s : Set entire), {n : ℤ | (h : ℂ → ℂ) n ≠ 0} ⊆ S := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem g hg => exact Set.subset_biUnion_of_mem (u := fun g : entire => {n : ℤ | (g : ℂ → ℂ) n ≠ 0}) hg
    | zero => intro n hn; exact absurd rfl hn
    | add x y _ _ hx hy =>
      intro n hn
      by_contra hc
      have h1 : (x : ℂ → ℂ) n = 0 := by by_contra h1; exact hc (hx h1)
      have h2 : (y : ℂ → ℂ) n = 0 := by by_contra h2; exact hc (hy h2)
      apply hn
      show (x : ℂ → ℂ) n + (y : ℂ → ℂ) n = 0
      rw [h1, h2, add_zero]
    | smul c x _ hx =>
      intro n hn
      apply hx
      intro hxn
      apply hn
      show (c : ℂ → ℂ) n * (x : ℂ → ℂ) n = 0
      rw [hxn, mul_zero]
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset hS.toFinset
  rw [Set.Finite.mem_toFinset] at hm
  set f : ℂ → ℂ := fun z => Complex.sin (z * Real.pi) with hf
  have hfd : Differentiable ℂ f := by
    intro z
    exact ((hasDerivAt_id z).mul_const (Real.pi : ℂ)).csin.differentiableAt
  have hdd : Differentiable ℂ (dslope f (m : ℂ)) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hfd.differentiableOn
  set h : entire := ⟨dslope f (m : ℂ), hdd⟩ with hh
  have hzero : ∀ n : ℤ, n ≠ m → (h : ℂ → ℂ) n = 0 := by
    intro n hnm
    have hne : (n : ℂ) ≠ (m : ℂ) := by exact_mod_cast hnm
    show dslope f (m : ℂ) n = 0
    rw [dslope_of_ne _ hne, slope_def_field]
    simp [hf, Complex.sin_int_mul_pi]
  have hhI : h ∈ mo481478_I := by
    show {n : ℤ | (h : ℂ → ℂ) n ≠ 0}.Finite
    refine (Set.finite_singleton m).subset ?_
    intro n hn
    by_contra hc
    exact hn (hzero n hc)
  have hmval : (h : ℂ → ℂ) m ≠ 0 := by
    show dslope f (m : ℂ) m ≠ 0
    rw [dslope_same]
    have hd : HasDerivAt f (Complex.cos ((m : ℂ) * Real.pi) * (1 * (Real.pi : ℂ))) (m : ℂ) :=
      ((hasDerivAt_id (m : ℂ)).mul_const (Real.pi : ℂ)).csin
    rw [hd.deriv]
    have hs0 : Complex.sin ((m : ℂ) * Real.pi) = 0 := Complex.sin_int_mul_pi m
    have hc0 : Complex.cos ((m : ℂ) * Real.pi) ≠ 0 := by
      intro hc
      have := Complex.sin_sq_add_cos_sq ((m : ℂ) * Real.pi)
      rw [hs0, hc] at this
      norm_num at this
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp [hc0, hpi]
  have := hsupp h (hs.symm ▸ hhI) hmval
  exact hm this
