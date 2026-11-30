import OMAStatements.S_mo_488582
import Mathlib

open OMA.S_mo_488582

lemma s19f_fiber (p : ℕ) [Fact p.Prime] (n : ℕ) (b : Gn p n) :
    (Finset.univ.filter (fun g : Gn p (n + 1) => redG p n g = b)).card = p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hsurj : Function.Surjective (redG p n) := ZMod.castHom_surjective _
  have hall : ∀ c : Gn p n, (Finset.univ.filter (fun g : Gn p (n + 1) => redG p n g = c)).card =
      (Finset.univ.filter (fun g : Gn p (n + 1) => redG p n g = b)).card := fun c =>
    AddMonoidHom.card_fiber_eq_of_mem_range (redG p n).toAddMonoidHom (hsurj c) (hsurj b)
  have htot := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Gn p (n + 1))))
    (t := (Finset.univ : Finset (Gn p n))) (f := redG p n) (fun _ _ => Finset.mem_univ _)
  have h1 : (Finset.univ : Finset (Gn p (n + 1))).card = p ^ (n + 1) := by simp [Gn]
  have h2 : (Finset.univ : Finset (Gn p n)).card = p ^ n := by simp [Gn]
  rw [Finset.sum_congr rfl (fun c _ => hall c), Finset.sum_const, h1, h2, smul_eq_mul] at htot
  have hpn : 0 < p ^ n := pow_pos hp n
  have h3 : p ^ n * p = p ^ n * (Finset.univ.filter (fun g : Gn p (n + 1) => redG p n g = b)).card := by
    rw [← pow_succ]; exact htot
  exact (Nat.eq_of_mul_eq_mul_left hpn h3).symm

lemma s19f_cor_single (p : ℕ) [Fact p.Prime] {X Y : Type} [Fintype X] [DecidableEq Y]
    (π : X → Y) (y : Y) (r : ℤ_[p]) :
    cor p π (AddMonoidAlgebra.single y r) =
      r • ∑ x ∈ Finset.univ.filter (fun x => π x = y), AddMonoidAlgebra.single x (1 : ℤ_[p]) := by
  simp [cor, AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single]

theorem OMA.solution : type_of% @OMA.S_mo_488582.main := by
  intro p _ n x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]
  | single a r =>
    rw [s19f_cor_single]
    simp only [proj]
    rw [AddMonoidAlgebra.mapDomainLinearMap_single, s19f_cor_single, map_smul, map_sum]
    simp only [AddMonoidAlgebra.mapDomainLinearMap_single]
    have hfil : Finset.univ.filter (fun x : An p (n + 1) => redA p n x = a) =
        (Finset.univ.filter (fun g : Gn p (n + 1) => redG p n g = a.1)) ×ˢ
          (Finset.univ.filter (fun g : Gn p (n + 1) => redG p n g = a.2)) := by
      ext x
      simp [redA, Prod.ext_iff]
    rw [hfil, Finset.sum_product]
    simp only [res, AddMonoidHom.coe_fst, Finset.sum_const, s19f_fiber]
    simp only [Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℤ_[p]]
    refine Finset.sum_congr rfl fun g _ => ?_
    exact smul_comm _ _ _
