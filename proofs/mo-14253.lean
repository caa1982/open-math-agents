import OMAStatements.S_mo_14253
import Mathlib

open OMA.S_mo_14253

/-- The monoid of the question is infinite (words alternate between the two generators, as
the asker notes), so its real monoid algebra is not spanned by four elements. We exhibit five
distinct elements 1, g1, g2, g1 g2, g2 g1 through a representation by maps of a 3-element set:
g1 acts as the transposition of 0 and 1, g2 as the idempotent sending 1 to 2. -/
def f14253 : Fin 2 → Function.End (Fin 3) :=
  ![(![1, 0, 2] : Fin 3 → Fin 3), (![0, 2, 2] : Fin 3 → Fin 3)]

def phi14253 : M →* Function.End (Fin 3) :=
  PresentedMonoid.lift f14253 (by
    intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [map_mul, FreeMonoid.lift_eval_of, map_one]
      funext x; fin_cases x <;> rfl
    · simp only [map_mul, FreeMonoid.lift_eval_of]
      funext x; fin_cases x <;> rfl)

def m14253 : Fin 5 → M := ![1, g1, g2, g1 * g2, g2 * g1]

def T14253 : Fin 5 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![1, 0, 2], ![0, 2, 2], ![1, 2, 2], ![2, 0, 2]]

lemma phi14253_m (i : Fin 5) : (phi14253 (m14253 i) : Fin 3 → Fin 3) = T14253 i := by
  fin_cases i <;> simp [m14253, phi14253, g1, g2, map_mul, PresentedMonoid.lift_of] <;>
    funext x <;> fin_cases x <;> rfl

lemma m14253_inj : Function.Injective m14253 := by
  intro i j hij
  have h := congrArg (fun z => (phi14253 z : Fin 3 → Fin 3)) hij
  simp only [phi14253_m] at h
  have key : ∀ i j : Fin 5, T14253 i = T14253 j → i = j := by decide
  exact key i j h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_14253.main) := by
  rintro ⟨g3, hg3⟩
  let w : Fin 4 → MonoidAlgebra ℝ M :=
    ![1, MonoidAlgebra.of ℝ M g1, MonoidAlgebra.of ℝ M g2, g3]
  let S := Submodule.span ℝ (Set.range w)
  have hS : ∀ r, r ∈ S := by
    intro r
    obtain ⟨a, b, c, d, rfl⟩ := hg3 r
    have h0 : w 0 ∈ S := Submodule.subset_span ⟨0, rfl⟩
    have h1 : w 1 ∈ S := Submodule.subset_span ⟨1, rfl⟩
    have h2 : w 2 ∈ S := Submodule.subset_span ⟨2, rfl⟩
    have h3 : w 3 ∈ S := Submodule.subset_span ⟨3, rfl⟩
    exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem a h0) (S.smul_mem b h1))
      (S.smul_mem c h2)) (S.smul_mem d h3)
  have hli : LinearIndependent ℝ (fun i : Fin 5 => MonoidAlgebra.of ℝ M (m14253 i)) := by
    have := (MonoidAlgebra.basis M ℝ).linearIndependent.comp m14253 m14253_inj
    convert this using 1
    funext i
    simp [MonoidAlgebra.basis_apply]
  let v : Fin 5 → S := fun i => ⟨MonoidAlgebra.of ℝ M (m14253 i), hS _⟩
  have hv : LinearIndependent ℝ v := LinearIndependent.of_comp S.subtype hli
  haveI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range w)
  have h5 := hv.fintype_card_le_finrank
  have h4 : Module.finrank ℝ S ≤ 4 := by
    have := finrank_range_le_card (R := ℝ) w
    simp only [Fintype.card_fin] at this
    exact this
  simp at h5
  omega
