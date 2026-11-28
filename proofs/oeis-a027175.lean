import OMAStatements.S_oeis_a027175
import Mathlib

namespace OMA.S_oeis_a027175

lemma h1 (n : ℕ) : 2 * (2*n+1).choose n = (2*n+2).choose (n+1) := by
  rw [show 2*n+2 = (2*n+1)+1 by ring, Nat.choose_succ_succ', Nat.choose_symm_of_eq_add (by omega : 2*n+1 = n + (n+1))]
  ring

lemma h2 (n : ℕ) : 2 * (2*n+3).choose (n+1) = (2*n+4).choose (n+2) := by
  have := h1 (n+1)
  rw [show 2*(n+1)+1 = 2*n+3 by ring, show 2*(n+1)+2 = 2*n+4 by ring] at this
  exact this

lemma h3 (n : ℕ) : (2*n+2).choose n * (n+2) = (2*n+2).choose (n+1) * (n+1) := by
  have := Nat.choose_succ_right_eq (2*n+2) n
  rw [this]; congr 1; omega

lemma hM (n : ℕ) : (n+1) * (2*n+2).choose (n+1) = 2*(2*n+1) * (2*n).choose n := by
  have := Nat.succ_mul_centralBinom_succ n
  simp only [Nat.centralBinom] at this
  have e : 2*(n+1) = 2*n+2 := by ring
  rw [e] at this
  simpa using this

def M (n : ℕ) : ℚ := (((2*n).choose n : ℕ) : ℚ)

lemma hMq (n : ℕ) : ((n:ℚ)+1) * M (n+1) = 2*(2*n+1) * M n := by
  have := hM n
  have e : 2*(n+1) = 2*n+2 := by ring
  unfold M
  rw [e]
  exact_mod_cast this

lemma ha (n : ℕ) : (a n : ℚ) = M (n+2)/2 + 3*M (n+1)/2 + ((n:ℚ)+1)*M (n+1)/((n:ℚ)+2) - 4 := by
  have e1 : (2:ℚ) * (((2*n+1).choose n : ℕ) : ℚ) = (((2*n+2).choose (n+1) : ℕ) : ℚ) := by exact_mod_cast h1 n
  have e2 : (2:ℚ) * (((2*n+3).choose (n+1) : ℕ) : ℚ) = (((2*n+4).choose (n+2) : ℕ) : ℚ) := by exact_mod_cast h2 n
  have e3 : (((2*n+2).choose n : ℕ) : ℚ) * ((n:ℚ)+2) = (((2*n+2).choose (n+1) : ℕ) : ℚ) * ((n:ℚ)+1) := by exact_mod_cast h3 n
  have m1 : M (n+1) = (((2*n+2).choose (n+1) : ℕ) : ℚ) := by
    unfold M; rw [show 2*(n+1) = 2*n+2 by ring]
  have m2 : M (n+2) = (((2*n+4).choose (n+2) : ℕ) : ℚ) := by
    unfold M; rw [show 2*(n+2) = 2*n+4 by ring]
  have hn : ((n:ℚ)+2) ≠ 0 := by positivity
  have q3 : (((2*n+2).choose n : ℕ) : ℚ) = ((n:ℚ)+1)*M (n+1)/((n:ℚ)+2) := by
    rw [m1]; field_simp; linarith
  simp only [a]
  push_cast
  rw [m1, m2] at *
  rw [q3, m1] 
  have := e1; have := e2
  linarith

end OMA.S_oeis_a027175

theorem OMA.solution : type_of% @OMA.S_oeis_a027175.main := by
  intro n
  open OMA.S_oeis_a027175 in
  have A := ha (n+2)
  have B := ha (n+1)
  have C := ha n
  have h0 := hMq n
  have h1 := hMq (n+1)
  have h2 := hMq (n+2)
  have h3 := hMq (n+3)
  push_cast at A B C h0 h1 h2 h3
  have e1 : OMA.S_oeis_a027175.M (n+1) = 2*(2*n+1)*OMA.S_oeis_a027175.M n/(n+1) := by
    field_simp; linarith
  have e2 : OMA.S_oeis_a027175.M (n+2) = 2*(2*(n+1)+1)*OMA.S_oeis_a027175.M (n+1)/(n+2) := by
    field_simp; linarith
  have e3 : OMA.S_oeis_a027175.M (n+3) = 2*(2*(n+2)+1)*OMA.S_oeis_a027175.M (n+2)/(n+3) := by
    field_simp; linarith
  have e4 : OMA.S_oeis_a027175.M (n+4) = 2*(2*(n+3)+1)*OMA.S_oeis_a027175.M (n+3)/(n+4) := by
    field_simp; linarith
  have goalQ : 2 * ((n : ℚ) + 4) * (OMA.S_oeis_a027175.a (n + 2) : ℚ) + (-7 * (n : ℚ) - 26) * (OMA.S_oeis_a027175.a (n + 1) : ℚ) +
      2 * (-2 * (n : ℚ) - 3) * (OMA.S_oeis_a027175.a n : ℚ) + 12 * (-3 * (n : ℚ) - 8) = 0 := by
    rw [A, B, C]
    simp only [show n + 2 + 2 = n + 4 by ring, show n + 2 + 1 = n + 3 by ring, show n+1+2 = n+3 by ring, show n + 1 + 1 = n+2 by ring]
    rw [e4, e3, e2, e1]
    field_simp
    ring
  exact_mod_cast goalQ
