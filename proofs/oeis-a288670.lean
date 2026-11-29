import OMAStatements.S_oeis_a288670
import Mathlib

open OMA.S_oeis_a288670

def good : List Bool → Bool
  | [] => true
  | [_] => false
  | false :: false :: w => good w
  | true :: false :: w => good w
  | _ :: true :: w => good (true :: w)
termination_by w => w.length

lemma rw_app (u v : List Bool) (h : good u = true) :
    rewrite (u ++ v) = rewrite u ++ rewrite v := by
  induction u using rewrite.induct with
  | case1 => simp [rewrite]
  | case2 b => simp [good] at h
  | case3 w ih =>
    simp only [good] at h
    simp only [List.cons_append, rewrite, ih h, List.append_assoc]
  | case4 w ih =>
    simp only [good] at h
    simp only [List.cons_append, rewrite, ih h, List.append_assoc]
  | case5 b w ih =>
    simp only [good] at h
    have := ih h
    simp only [List.cons_append] at this ⊢
    simp only [rewrite, this, List.cons_append]

lemma good_app (u v : List Bool) (h : good u = true) (hv : good v = true) :
    good (u ++ v) = true := by
  induction u using good.induct with
  | case1 => simpa using hv
  | case2 b => simp [good] at h
  | case3 w ih =>
    simp only [good] at h
    simp only [List.cons_append, good, ih h]
  | case4 w ih =>
    simp only [good] at h
    simp only [List.cons_append, good, ih h]
  | case5 b w ih =>
    simp only [good] at h
    have := ih h
    simp only [List.cons_append] at this ⊢
    simp only [good, this]

lemma struct : ∀ n : ℕ, good (word n) = true ∧ good (word (n + 1)) = true ∧
    good (word (n + 2)) = true ∧ word (n + 3) = word n ++ word n ++ word (n + 1)
  | 0 => by simp [word, rewrite, good]
  | n + 1 => by
    obtain ⟨h0, h1, h2, h3⟩ := struct n
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [show n + 1 + 2 = n + 3 by ring, h3]
      exact good_app _ _ (good_app _ _ h0 h0) h1
    · rw [show n + 1 + 3 = (n + 3) + 1 by ring]
      show rewrite (word (n + 3)) = rewrite (word n) ++ rewrite (word n) ++ rewrite (word (n + 1))
      rw [h3, List.append_assoc, rw_app _ _ h0, rw_app _ _ h0, List.append_assoc]

theorem OMA.solution : type_of% @OMA.S_oeis_a288670.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n <;> simp [word, rewrite, reference]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      rw [(struct m).2.2.2]
      simp only [List.length_append]
      rw [ih m (by omega), ih (m + 1) (by omega)]
      show _ = reference (m + 1) + 2 * reference m
      ring
