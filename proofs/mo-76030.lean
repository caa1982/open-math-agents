import OMAStatements.S_mo_76030
import Mathlib

open OMA.S_mo_76030

theorem OMA.solution : type_of% @OMA.S_mo_76030.main := by
  intro p hp
  haveI := Fact.mk hp
  classical
  have hp2 := hp.two_le
  have hcop : ∀ a : ℕ, 1 ≤ a → a ≤ p - 1 → Nat.Coprime a p := by
    intro a h1 h2
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
      (fun h => by have := Nat.le_of_dvd (by omega) h; omega))
  have h1 : ∀ g : ℕ → ℚ, ∑ a ∈ Finset.Icc 1 (p - 1), g (orderOf ((a : ℕ) : ZMod p)) =
      ∑ u : (ZMod p)ˣ, g (orderOf u) := by
    intro g
    refine Finset.sum_nbij' (fun a => if h : Nat.Coprime a p then ZMod.unitOfCoprime a h else 1)
      (fun u => (u : ZMod p).val) ?_ ?_ ?_ ?_ ?_
    · intro a _; simp
    · intro u _
      have hne : (u : ZMod p) ≠ 0 := Units.ne_zero u
      have h3 := ZMod.val_lt (u : ZMod p)
      have h4 : (u : ZMod p).val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
      simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc]
      omega
    · intro a ha
      simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc] at ha
      have hc := hcop a ha.1 ha.2
      rw [dif_pos hc, ZMod.coe_unitOfCoprime, ZMod.val_natCast]
      exact Nat.mod_eq_of_lt (by omega)
    · intro u _
      have hne : (u : ZMod p) ≠ 0 := Units.ne_zero u
      have h3 := ZMod.val_lt (u : ZMod p)
      have h4 : (u : ZMod p).val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
      have hc := hcop (u : ZMod p).val (by omega) (by omega)
      rw [dif_pos hc]
      ext
      simp [ZMod.natCast_zmod_val]
    · intro a ha
      simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc] at ha
      have hc := hcop a ha.1 ha.2
      rw [dif_pos hc, ← orderOf_units, ZMod.coe_unitOfCoprime]
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have h2 : ∀ g : ℕ → ℚ, ∑ u : (ZMod p)ˣ, g (orderOf u) =
      ∑ d ∈ (p - 1).divisors, (Nat.totient d : ℚ) * g d := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to (g := orderOf) (t := (p - 1).divisors)]
    · apply Finset.sum_congr rfl
      intro d hd
      have hdd : d ∣ Fintype.card (ZMod p)ˣ := by
        rw [hcard]; exact Nat.dvd_of_mem_divisors hd
      rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
        Finset.sum_const, nsmul_eq_mul, IsCyclic.card_orderOf_eq_totient hdd]
    · intro u _
      rw [Nat.mem_divisors]
      refine ⟨?_, by omega⟩
      rw [← hcard]
      exact orderOf_dvd_card
  rw [h1 (fun d => ((p : ℚ) - 1) / (d : ℚ)), h2 (fun d => ((p : ℚ) - 1) / (d : ℚ)), Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring
