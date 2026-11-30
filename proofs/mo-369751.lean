import OMAStatements.S_mo_369751
import Mathlib

open OMA.S_mo_369751

theorem OMA.solution : type_of% @OMA.S_mo_369751.main := by
  intro n U V hU hV
  classical
  have hpU : ∀ p ∈ U, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hU hp)
  have hpV : ∀ p ∈ V, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hV hp)
  have hUe : (∏ p ∈ U ∩ V, p) * (∏ p ∈ U \ V, p) = ∏ p ∈ U, p :=
    Finset.prod_inter_mul_prod_diff U V (fun p => p)
  have hVe : (∏ p ∈ U ∩ V, p) * (∏ p ∈ V \ U, p) = ∏ p ∈ V, p := by
    rw [Finset.inter_comm]; exact Finset.prod_inter_mul_prod_diff V U (fun p => p)
  have hcop : Nat.Coprime (∏ p ∈ U \ V, p) (∏ p ∈ V \ U, p) := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    rw [Finset.mem_sdiff] at hp hq
    rw [Nat.coprime_primes (hpU p hp.1) (hpV q hq.1)]
    rintro rfl
    exact hp.2 hq.1
  have hI : 0 < ∏ p ∈ U ∩ V, p :=
    Finset.prod_pos (fun p hp => (hpU p (Finset.mem_inter.mp hp).1).pos)
  have hg : Nat.gcd (∏ p ∈ U, p) (∏ p ∈ V, p) = ∏ p ∈ U ∩ V, p := by
    rw [← hUe, ← hVe, Nat.gcd_mul_left, hcop, mul_one]
  refine ⟨?_, hg.symm⟩
  have hsd : symmDiff U V = (U \ V) ∪ (V \ U) := by
    rw [symmDiff_def]; rfl
  have hdisj : Disjoint (U \ V) (V \ U) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
  rw [hsd, Finset.prod_union hdisj, hg, ← hUe, ← hVe]
  have : (∏ p ∈ U ∩ V, p) * (∏ p ∈ U \ V, p) * ((∏ p ∈ U ∩ V, p) * ∏ p ∈ V \ U, p) =
      ((∏ p ∈ U \ V, p) * ∏ p ∈ V \ U, p) * (∏ p ∈ U ∩ V, p) ^ 2 := by ring
  rw [this, Nat.mul_div_cancel _ (pow_pos hI 2)]
