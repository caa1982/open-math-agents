import OMAStatements.S_mo_132109
import Mathlib

open OMA.S_mo_132109

open CategoryTheory Limits Opposite

/- Proof. For a projective P the functor A(P, -) is additive, left exact (a hom functor preserves
limits) and preserves epimorphisms, hence is exact and preserves homology. So a quasi-isomorphism
is sent to a quasi-isomorphism. Conversely, homology commutes with A(P, -), so the hypothesis says
that A(P, H(f)) is bijective for every projective P; with enough projectives this forces H(f) to be
a monomorphism (cover its kernel by a projective) and an epimorphism (lift a projective cover of
the target), hence an isomorphism in the abelian category. -/

section

variable {A : Type} [Category.{0} A] [Abelian A]

instance hvPres (P : A) [Projective P] : (preadditiveCoyoneda.obj (op P)).PreservesHomology := by
  have hE : (preadditiveCoyoneda.obj (op P)).PreservesEpimorphisms :=
    (Projective.projective_iff_preservesEpimorphisms_preadditiveCoyoneda_obj P).mp inferInstance
  have hL : PreservesFiniteLimits (preadditiveCoyoneda.obj (op P)) := inferInstance
  have h1 : ∀ (S : ShortComplex A), S.ShortExact →
      (S.map (preadditiveCoyoneda.obj (op P))).Exact ∧
        Mono ((preadditiveCoyoneda.obj (op P)).map S.f) :=
    ((Functor.preservesFiniteLimits_tfae (preadditiveCoyoneda.obj (op P))).out 3 0).mp hL
  have h2 : ∀ (S : ShortComplex A), S.ShortExact →
      (S.map (preadditiveCoyoneda.obj (op P))).Exact ∧
        Epi ((preadditiveCoyoneda.obj (op P)).map S.g) := by
    intro S hS
    haveI := hS.epi_g
    exact ⟨(h1 S hS).1, inferInstance⟩
  have hC : PreservesFiniteColimits (preadditiveCoyoneda.obj (op P)) :=
    ((Functor.preservesFiniteColimits_tfae (preadditiveCoyoneda.obj (op P))).out 0 3).mp h2
  have h3 : PreservesFiniteLimits (preadditiveCoyoneda.obj (op P)) ∧
      PreservesFiniteColimits (preadditiveCoyoneda.obj (op P)) := ⟨hL, hC⟩
  exact ((Functor.exact_tfae (preadditiveCoyoneda.obj (op P))).out 3 2).mp h3

lemma hv_iso [EnoughProjectives A] {X Y : A} (g : X ⟶ Y)
    (h : ∀ P : A, Projective P → IsIso ((preadditiveCoyoneda.obj (op P)).map g)) : IsIso g := by
  have hb : ∀ P : A, Projective P → Function.Bijective (fun u : P ⟶ X => u ≫ g) := by
    intro P hP
    have := h P hP
    have h2 : IsIso ((forget AddCommGrpCat).map ((preadditiveCoyoneda.obj (op P)).map g)) :=
      inferInstance
    exact (isIso_iff_bijective _).mp h2
  have hmono : Mono g := by
    rw [Preadditive.mono_iff_cancel_zero]
    intro Z u hu
    have h0 : Projective.π Z ≫ u = 0 := (hb _ inferInstance).1
      (show (Projective.π Z ≫ u) ≫ g = (0 : Projective.over Z ⟶ X) ≫ g by simp [hu])
    exact (cancel_epi (Projective.π Z)).mp (by rw [h0, comp_zero])
  have hepi : Epi g := by
    obtain ⟨u, hu⟩ := (hb (Projective.over Y) inferInstance).2 (Projective.π Y)
    have hu' : u ≫ g = Projective.π Y := hu
    exact epi_of_epi_fac hu'
  exact isIso_of_mono_of_epi g

end

theorem OMA.solution : type_of% @OMA.S_mo_132109.main := by
  intro A _ _ _ ι c X Y f
  constructor
  · intro hf P hP
    haveI := hP
    infer_instance
  · intro h
    rw [quasiIso_iff]
    intro i
    rw [quasiIsoAt_iff]
    have γ : ShortComplex.LeftHomologyMapData ((HomologicalComplex.shortComplexFunctor A c i).map f)
        ((HomologicalComplex.shortComplexFunctor A c i).obj X).leftHomologyData
        ((HomologicalComplex.shortComplexFunctor A c i).obj Y).leftHomologyData := default
    rw [γ.quasiIso_iff]
    apply hv_iso
    intro P hP
    haveI := hP
    have h4 := h P hP
    rw [quasiIso_iff] at h4
    have h5 := h4 i
    rw [quasiIsoAt_iff] at h5
    have h6 : ShortComplex.QuasiIso ((preadditiveCoyoneda.obj (op P)).mapShortComplex.map
        ((HomologicalComplex.shortComplexFunctor A c i).map f)) := h5
    rw [(γ.map (preadditiveCoyoneda.obj (op P))).quasiIso_iff,
      ShortComplex.LeftHomologyMapData.map_φH] at h6
    exact h6
