import OMAStatements.S_mo_363491
import Mathlib

open OMA.S_mo_363491

namespace OMA.S_mo_363491.Dis

open SimpleGraph Equiv

def E1 : SimpleGraph (Fin 5) where
  Adj a b := a.val + b.val = 1
  symm := ⟨fun (a b : Fin 5) (h : a.val + b.val = 1) => show b.val + a.val = 1 by omega⟩
  loopless := ⟨fun (a : Fin 5) (h : a.val + a.val = 1) => by omega⟩

instance instE1 : DecidableRel E1.Adj := fun a b => inferInstanceAs (Decidable (a.val + b.val = 1))

def rotP (G : SimpleGraph (Fin 5)) (nx pv : Fin 5 → Fin 5 → Fin 5)
    (h : ∀ v w, G.Adj v w → G.Adj v (nx v w) ∧ G.Adj v (pv v w) ∧ pv v (nx v w) = w ∧
      nx v (pv v w) = w) : Perm G.Dart where
  toFun d := ⟨(d.fst, nx d.fst d.snd), (h _ _ d.adj).1⟩
  invFun d := ⟨(d.fst, pv d.fst d.snd), (h _ _ d.adj).2.1⟩
  left_inv d := by
    apply Dart.ext
    have h1 := (h _ _ d.adj).2.2.1
    simp only at h1 ⊢
    rw [h1]
  right_inv d := by
    apply Dart.ext
    have h1 := (h _ _ d.adj).2.2.2
    simp only at h1 ⊢
    rw [h1]

def mkRS (G : SimpleGraph (Fin 5)) (nx pv : Fin 5 → Fin 5 → Fin 5)
    (h : ∀ v w, G.Adj v w → G.Adj v (nx v w) ∧ G.Adj v (pv v w) ∧ pv v (nx v w) = w ∧
      nx v (pv v w) = w)
    (hc : ∀ x y : G.Dart, x.fst = y.fst → (rotP G nx pv h).SameCycle x y) : RotationSystem G where
  rot := rotP G nx pv h
  fst_rot d := rfl
  isCycleOn v := by
    refine ⟨⟨fun d hd => hd, (rotP G nx pv h).injective.injOn, fun y hy => ?_⟩,
      fun x hx y hy => hc x y (hx.trans hy.symm)⟩
    exact ⟨(rotP G nx pv h).symm y, hy, by simp⟩

def nxK : Fin 5 → Fin 5 → Fin 5 :=
  ![![0, 2, 3, 4, 1], ![2, 1, 3, 4, 0], ![1, 3, 2, 4, 0], ![1, 2, 4, 3, 0], ![1, 2, 3, 0, 4]]
def pvK : Fin 5 → Fin 5 → Fin 5 :=
  ![![0, 4, 1, 2, 3], ![4, 1, 0, 2, 3], ![4, 0, 2, 1, 3], ![4, 0, 1, 3, 2], ![3, 0, 1, 2, 4]]
def nxE : Fin 5 → Fin 5 → Fin 5 :=
  ![![0, 1, 3, 4, 2], ![0, 1, 4, 2, 3], ![4, 3, 2, 0, 1], ![2, 4, 1, 3, 0], ![3, 2, 0, 1, 4]]
def pvE : Fin 5 → Fin 5 → Fin 5 :=
  ![![0, 1, 4, 2, 3], ![0, 1, 3, 4, 2], ![3, 4, 2, 1, 0], ![4, 2, 0, 3, 1], ![2, 3, 1, 0, 4]]

theorem hK : ∀ v w, (⊤ : SimpleGraph (Fin 5)).Adj v w → (⊤ : SimpleGraph (Fin 5)).Adj v (nxK v w) ∧
    (⊤ : SimpleGraph (Fin 5)).Adj v (pvK v w) ∧ pvK v (nxK v w) = w ∧ nxK v (pvK v w) = w := by
  decide

theorem hE : ∀ v w, E1ᶜ.Adj v w → E1ᶜ.Adj v (nxE v w) ∧
    E1ᶜ.Adj v (pvE v w) ∧ pvE v (nxE v w) = w ∧ nxE v (pvE v w) = w := by
  decide

theorem hcK : ∀ x y : (⊤ : SimpleGraph (Fin 5)).Dart, x.fst = y.fst →
    (rotP ⊤ nxK pvK hK).SameCycle x y := by
  decide +kernel

theorem hcE : ∀ x y : E1ᶜ.Dart, x.fst = y.fst →
    (rotP E1ᶜ nxE pvE hE).SameCycle x y := by
  decide +kernel

theorem card_q {α : Type} [Fintype α] [DecidableEq α] (f : Perm α) :
    Nat.card (Quotient (Perm.SameCycle.setoid f)) =
      @Fintype.card _ (@Quotient.fintype _ _ (Perm.SameCycle.setoid f)
        (fun a b => (inferInstance : Decidable (f.SameCycle a b)))) := by
  let _ : DecidableRel (Perm.SameCycle.setoid f).r := fun a b => (inferInstance : Decidable (f.SameCycle a b))
  exact Nat.card_eq_fintype_card

theorem fK : (mkRS ⊤ nxK pvK hK hcK).numFaces = 3 := by
  unfold RotationSystem.numFaces RotationSystem.facePerm
  rw [card_q, Nat.card_eq_fintype_card]
  decide +kernel

theorem fE : (mkRS E1ᶜ nxE pvE hE hcE).numFaces = 6 := by
  unfold RotationSystem.numFaces RotationSystem.facePerm
  rw [card_q, Nat.card_eq_fintype_card]
  decide +kernel

theorem cK : Nat.card (⊤ : SimpleGraph (Fin 5)).ConnectedComponent = 1 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem cE : Nat.card (E1ᶜ).ConnectedComponent = 1 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem cE1 : Nat.card E1.ConnectedComponent = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem cB : Nat.card (⊥ : SimpleGraph (Fin 5)).ConnectedComponent = 5 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem eK : Nat.card (⊤ : SimpleGraph (Fin 5)).edgeSet = 10 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem eE : Nat.card (E1ᶜ).edgeSet = 9 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem eE1 : Nat.card E1.edgeSet = 1 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem eB : Nat.card (⊥ : SimpleGraph (Fin 5)).edgeSet = 0 := by
  simp

theorem hI (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj] : ∀ v w, G.Adj v w → G.Adj v ((fun _ w => w) v w) ∧
    G.Adj v ((fun _ w => w) v w) ∧ (fun (_ w : Fin 5) => w) v ((fun _ w => w) v w) = w ∧
    (fun (_ w : Fin 5) => w) v ((fun _ w => w) v w) = w :=
  fun _ _ h => ⟨h, h, rfl, rfl⟩

theorem hcB : ∀ x y : (⊥ : SimpleGraph (Fin 5)).Dart, x.fst = y.fst →
    (rotP ⊥ _ _ (hI ⊥)).SameCycle x y := by
  decide +kernel

theorem hcE1 : ∀ x y : E1.Dart, x.fst = y.fst →
    (rotP E1 _ _ (hI E1)).SameCycle x y := by
  decide +kernel

theorem fB : (mkRS ⊥ _ _ (hI ⊥) hcB).numFaces = 5 := by
  unfold RotationSystem.numFaces RotationSystem.facePerm
  rw [card_q, Nat.card_eq_fintype_card]
  decide +kernel

theorem fE1 : (mkRS E1 _ _ (hI E1) hcE1).numFaces = 4 := by
  unfold RotationSystem.numFaces RotationSystem.facePerm
  rw [card_q, Nat.card_eq_fintype_card]
  decide +kernel

theorem genus_zero {G : SimpleGraph (Fin 5)} (ρ : RotationSystem G)
    (h : Nat.card (Fin 5) + ρ.numFaces + 2 * 0 =
      2 * Nat.card G.ConnectedComponent + Nat.card G.edgeSet) : genus G = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl ⟨ρ, h⟩)

theorem orbits3 {α : Type} [Fintype α] [DecidableEq α] (f : Perm α) (h1 : ∀ x, f x ≠ x)
    (h2 : ∀ x, f (f x) ≠ x) : 3 * Nat.card (Quotient (Perm.SameCycle.setoid f)) ≤ Fintype.card α := by
  classical
  rw [Nat.card_eq_fintype_card]
  have key := Finset.card_eq_sum_card_fiberwise (f := Quotient.mk (Perm.SameCycle.setoid f))
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  rw [Finset.card_univ] at key
  rw [key, mul_comm, Fintype.card, ← smul_eq_mul]
  apply Finset.card_nsmul_le_sum
  intro b _
  induction b using Quotient.inductionOn with
  | h x =>
    have hsub : ({x, f x, f (f x)} : Finset α) ⊆
        Finset.univ.filter (fun a => Quotient.mk (Perm.SameCycle.setoid f) a =
          Quotient.mk (Perm.SameCycle.setoid f) x) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Quotient.sound
      show f.SameCycle a x
      rcases ha with rfl | rfl | rfl
      · exact Perm.SameCycle.refl _ _
      · simpa using Perm.SameCycle.refl f x
      · simpa using Perm.SameCycle.refl f x
    have h3 : ({x, f x, f (f x)} : Finset α).card = 3 :=
      Finset.card_eq_three.mpr ⟨x, f x, f (f x), (h1 x).symm, (h2 x).symm, (h1 (f x)).symm, rfl⟩
    exact h3 ▸ Finset.card_le_card hsub

theorem nontriv (v : Fin 5) : ({x : (⊤ : SimpleGraph (Fin 5)).Dart | x.fst = v}).Nontrivial := by
  have a1 : v ≠ v + 1 := by revert v; decide
  have a2 : v ≠ v + 2 := by revert v; decide
  have a3 : v + 1 ≠ v + 2 := by revert v; decide
  refine ⟨⟨(v, v + 1), by simpa using a1⟩, rfl, ⟨(v, v + 2), by simpa using a2⟩, rfl, ?_⟩
  intro h
  exact a3 (congrArg (fun d : (⊤ : SimpleGraph (Fin 5)).Dart => d.snd) h)

theorem fp_fst {G : SimpleGraph (Fin 5)} (ρ : RotationSystem G) (d : G.Dart) :
    (ρ.facePerm d).fst = d.snd := ρ.fst_rot _

theorem faces_le (ρ : RotationSystem (⊤ : SimpleGraph (Fin 5))) : ρ.numFaces ≤ 6 := by
  have hiso : Nat.card {v : Fin 5 // ∀ w : Fin 5, ¬ (⊤ : SimpleGraph (Fin 5)).Adj v w} = 0 := by
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  have hd : Fintype.card (⊤ : SimpleGraph (Fin 5)).Dart = 20 := by decide +kernel
  have h1 : ∀ d, ρ.facePerm d ≠ d := fun d h =>
    d.adj.ne ((congrArg (fun x : (⊤ : SimpleGraph (Fin 5)).Dart => x.fst) h).symm.trans (fp_fst ρ d))
  have h2 : ∀ d, ρ.facePerm (ρ.facePerm d) ≠ d := by
    intro d h
    have ef : (ρ.facePerm d).fst = d.snd := fp_fst ρ d
    have es : (ρ.facePerm d).snd = d.fst :=
      (fp_fst ρ _).symm.trans (congrArg (fun x : (⊤ : SimpleGraph (Fin 5)).Dart => x.fst) h)
    have hed : ρ.facePerm d = d.symm := Dart.ext _ _ (Prod.ext ef es)
    exact (ρ.isCycleOn d.snd).apply_ne (nontriv d.snd) rfl hed
  have h3 := orbits3 ρ.facePerm h1 h2
  unfold RotationSystem.numFaces
  omega

theorem gK : genus (⊤ : SimpleGraph (Fin 5)) ≠ 0 := by
  intro h0
  unfold genus at h0
  have hne : ({g : ℕ | ∃ ρ : RotationSystem (⊤ : SimpleGraph (Fin 5)),
      Nat.card (Fin 5) + ρ.numFaces + 2 * g =
        2 * Nat.card (⊤ : SimpleGraph (Fin 5)).ConnectedComponent +
          Nat.card (⊤ : SimpleGraph (Fin 5)).edgeSet}).Nonempty :=
    ⟨2, mkRS ⊤ nxK pvK hK hcK, by rw [fK, cK, eK, Nat.card_fin]⟩
  have hm := Nat.sInf_mem hne
  rw [h0] at hm
  obtain ⟨ρ, hρ⟩ := hm
  have := faces_le ρ
  rw [cK, eK, Nat.card_fin] at hρ
  omega

end OMA.S_mo_363491.Dis

open OMA.S_mo_363491.Dis

/-- The honest answer to the question is no: the genus of the complement is not a function of
n and the genus of G. On 5 vertices, the edgeless graph and the graph with a single edge are both
planar (genus 0), but their complements are K5 (genus at least 1: every face of a rotation system
of K5 has at least 3 darts, so at most 6 faces, while genus 0 needs 7) and K5 minus an edge,
which is planar (an explicit rotation system with 6 faces, the triangular bipyramid). The single
edge graph is a generic example where the guess genus K_n - g predicts genus 1 but the answer is 0. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363491.main) := by
  rintro ⟨f, hf⟩
  have hB := hf 5 ⊥
  have hE1 := hf 5 E1
  rw [compl_bot] at hB
  have g0 : genus (⊥ : SimpleGraph (Fin 5)) = 0 :=
    genus_zero (mkRS ⊥ _ _ (hI ⊥) hcB) (by rw [fB, cB, eB, Nat.card_fin])
  have g1 : genus E1 = 0 :=
    genus_zero (mkRS E1 _ _ (hI E1) hcE1) (by rw [fE1, cE1, eE1, Nat.card_fin])
  have g2 : genus E1ᶜ = 0 :=
    genus_zero (mkRS E1ᶜ nxE pvE hE hcE) (by rw [fE, cE, eE, Nat.card_fin])
  rw [g0] at hB
  rw [g1] at hE1
  exact gK (hB.trans (hE1.symm.trans g2))
