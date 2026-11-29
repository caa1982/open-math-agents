import OMAStatements.S_oeis_a383249
import Mathlib

open OMA.S_oeis_a383249

section G
variable {P : ℕ → Prop} {F : ℕ → ℕ → Prop} {u : ℕ → Finset ℕ} {p c : ℕ → ℕ}

theorem G_mem (hu : ∀ n, u (n + 1) = insert (c n) (u n)) :
    ∀ n x, x ∈ u n → x ∈ u 0 ∨ ∃ i < n, c i = x := by
  intro n
  induction n with
  | zero => intro x hx; exact Or.inl hx
  | succ n ih =>
    intro x hx
    rw [hu, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact Or.inr ⟨n, by omega, rfl⟩
    · rcases ih x hx with h | ⟨i, hi, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, rfl⟩

theorem G_used (hu : ∀ n, u (n + 1) = insert (c n) (u n)) :
    ∀ n, ∀ i < n, c i ∈ u n := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [hu, Finset.mem_insert]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · exact Or.inr (ih i h)
    · exact Or.inl rfl

theorem G_spec (hc : ∀ n, c n = sInf {m | P m ∧ m ∉ u n ∧ F (p n) m})
    (n : ℕ) (hne : ∃ m, P m ∧ m ∉ u n ∧ F (p n) m) :
    P (c n) ∧ c n ∉ u n ∧ F (p n) (c n) := by
  rw [hc]; exact Nat.sInf_mem hne

theorem G_le (hc : ∀ n, c n = sInf {m | P m ∧ m ∉ u n ∧ F (p n) m})
    (n m : ℕ) (h : P m ∧ m ∉ u n ∧ F (p n) m) : c n ≤ m := by
  rw [hc]; exact Nat.sInf_le h

theorem G_ne (hc : ∀ n, c n = sInf {m | P m ∧ m ∉ u n ∧ F (p n) m})
    (hp : ∀ n, p (n + 1) = c n) (Q : ℕ → Prop) (hQ0 : Q (p 0)) (hPQ : ∀ m, P m → Q m)
    (r : ℕ → ℕ) (hr : Function.Injective r) (hrP : ∀ j, P (r j))
    (hrF : ∀ x j, Q x → F x (r j)) :
    ∀ n, Q (p n) ∧ ∃ m, P m ∧ m ∉ u n ∧ F (p n) m := by
  have ex : ∀ n, Q (p n) → ∃ m, P m ∧ m ∉ u n ∧ F (p n) m := by
    intro n hQ
    obtain ⟨x, ⟨j, rfl⟩, hj⟩ :=
      (Set.infinite_range_of_injective hr).exists_notMem_finset (u n)
    exact ⟨r j, hrP j, hj, hrF _ j hQ⟩
  intro n
  induction n with
  | zero => exact ⟨hQ0, ex 0 hQ0⟩
  | succ n ih =>
    have hQ : Q (p (n + 1)) := by rw [hp]; exact hPQ _ (G_spec hc n ih.2).1
    exact ⟨hQ, ex _ hQ⟩

theorem G_hit (hc : ∀ n, c n = sInf {m | P m ∧ m ∉ u n ∧ F (p n) m})
    (hu : ∀ n, u (n + 1) = insert (c n) (u n))
    (hne : ∀ n, ∃ m, P m ∧ m ∉ u n ∧ F (p n) m)
    (m : ℕ) (hP : P m) (hm0 : m ∉ u 0) (hF : ∀ N, ∃ n, N < n ∧ F (p n) m) :
    ∃ n, c n = m := by
  by_contra hno
  simp only [not_exists] at hno
  have hmu : ∀ n, m ∉ u n := by
    intro n hm
    rcases G_mem hu n m hm with h | ⟨i, _, hi⟩
    · exact hm0 h
    · exact hno i hi
  have hinj : Function.Injective c := by
    intro i j hij
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · have := G_used hu j i h
      rw [hij] at this
      exact (G_spec hc j (hne j)).2.1 this
    · have := G_used hu i j h
      rw [← hij] at this
      exact (G_spec hc i (hne i)).2.1 this
  have hS : {n | F (p n) m}.Infinite := Set.infinite_of_forall_exists_gt (fun N => by
    obtain ⟨n, h1, h2⟩ := hF N; exact ⟨n, h2, h1⟩)
  have himg := hS.image hinj.injOn
  exact (Set.finite_Iic m).not_infinite (Set.Infinite.mono (by
    rintro _ ⟨n, hn, rfl⟩; exact G_le hc n m ⟨hP, hmu n, hn⟩) himg)

theorem G_fam (hc : ∀ n, c n = sInf {m | P m ∧ m ∉ u n ∧ F (p n) m})
    (hu : ∀ n, u (n + 1) = insert (c n) (u n)) (hp : ∀ n, p (n + 1) = c n)
    (hne : ∀ n, ∃ m, P m ∧ m ∉ u n ∧ F (p n) m)
    (r : ℕ → ℕ) (hr : Function.Injective r) (hrP : ∀ j, P (r j))
    (hr0 : ∀ j, r j ∉ u 0) (hrF : ∀ n j, F (p n) (r j))
    (m : ℕ) (hP : P m) (hm0 : m ∉ u 0) (hFm : ∀ j, F (r j) m) : ∃ n, c n = m := by
  have happ : ∀ j, ∃ n, c n = r j := fun j =>
    G_hit hc hu hne (r j) (hrP j) (hr0 j) (fun N => ⟨N + 1, by omega, hrF _ j⟩)
  choose g hg using happ
  have hginj : Function.Injective g := by
    intro i j h; apply hr; rw [← hg i, ← hg j, h]
  apply G_hit hc hu hne m hP hm0
  intro N
  obtain ⟨x, ⟨j, rfl⟩, hj⟩ :=
    (Set.infinite_range_of_injective hginj).exists_notMem_finset (Finset.range (N + 1))
  rw [Finset.mem_range, not_lt] at hj
  refine ⟨g j + 1, by omega, ?_⟩
  rw [hp, hg]; exact hFm j

end G

theorem chain_iff (R : ℕ → ℕ → Prop) : ∀ L : List ℕ,
    L.IsChain R ↔ ∀ x y, [x, y] <:+: L → R x y
  | [] => by
    simp only [List.isChain_nil, true_iff]
    intro x y h; have := h.length_le; simp at this
  | [a] => by
    simp only [List.isChain_singleton, true_iff]
    intro x y h; have := h.length_le; simp at this
  | a :: b :: t => by
    rw [List.isChain_cons_cons, chain_iff R (b :: t)]
    constructor
    · rintro ⟨hab, h⟩ x y hxy
      rcases List.infix_cons_iff.1 hxy with hp | hi
      · simp only [List.cons_prefix_cons, List.nil_prefix, and_true] at hp
        obtain ⟨rfl, rfl⟩ := hp; exact hab
      · exact h x y hi
    · intro h
      refine ⟨h a b ?_, fun x y hxy => h x y (hxy.trans (List.suffix_cons _ _).isInfix)⟩
      exact (List.prefix_cons_inj _).2 (by simp) |>.isInfix

theorem digits_fam (L : List ℕ) (h1 : ∀ l ∈ L, l < 10) (h2 : ∀ h : L ≠ [], L.getLast h ≠ 0) :
    Nat.digits 10 (Nat.ofDigits 10 L) = L :=
  Nat.digits_ofDigits 10 (by norm_num) L h1 h2

theorem fam_inj (f : ℕ → List ℕ) (hf : Function.Injective f) (h1 : ∀ j, ∀ l ∈ f j, l < 10)
    (h2 : ∀ j, ∀ h : f j ≠ [], (f j).getLast h ≠ 0) :
    Function.Injective (fun j => Nat.ofDigits 10 (f j)) := by
  intro i j hij
  apply hf
  have := congrArg (Nat.digits 10) hij
  simp only at this
  rwa [digits_fam _ (h1 i) (h2 i), digits_fam _ (h1 j) (h2 j)] at this

theorem head_rev_ne (m : ℕ) (hm : 0 < m) : (Nat.digits 10 m).reverse.headD 0 ≠ 0 := by
  have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 (by omega)
  have := Nat.getLast_digit_ne_zero 10 (show m ≠ 0 by omega)
  rw [← List.head_reverse (by simpa using hne)] at this
  rw [List.headD_eq_head?_getD, List.head?_eq_some_head (by simpa using hne)]
  exact this

theorem head_rev_mem (m : ℕ) (hm : 0 < m) :
    (Nat.digits 10 m).reverse.headD 0 ∈ Nat.digits 10 m := by
  have hne : (Nat.digits 10 m).reverse ≠ [] := by
    simpa using Nat.digits_ne_nil_iff_ne_zero.2 (show m ≠ 0 by omega)
  rw [List.headD_eq_head?_getD, List.head?_eq_some_head hne]
  exact List.mem_reverse.1 (List.head_mem hne)

theorem head_mem (m : ℕ) (hm : 0 < m) : (Nat.digits 10 m).headD 0 ∈ Nat.digits 10 m := by
  have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 (by omega)
  rw [List.headD_eq_head?_getD, List.head?_eq_some_head hne]
  exact List.head_mem hne

theorem dig_lt (m d : ℕ) (h : d ∈ Nat.digits 10 m) : d < 10 :=
  Nat.digits_lt_base (by norm_num) h

theorem OMA.solution : type_of% @OMA.S_oeis_a383249.main := by
  have hc : ∀ n, a (n + 1) = sInf {m | (0 < m ∧ admissible m) ∧ m ∉ (state n).1 ∧
      follows (state n).2 m} := by
    intro n
    show sInf _ = sInf _
    congr 1; ext m; simp only [Set.mem_setOf_eq, and_assoc]
  have hu : ∀ n, (state (n + 1)).1 = insert (a (n + 1)) (state n).1 := fun n => rfl
  have hp : ∀ n, (state (n + 1)).2 = a (n + 1) := fun n => rfl
  let f : ℕ → List ℕ := fun j => List.replicate (j + 1) 0 ++ [2]
  have hf1 : ∀ j, ∀ l ∈ f j, l < 10 := by
    intro j l hl; simp only [f, List.mem_append, List.mem_replicate, List.mem_singleton] at hl
    omega
  have hf2 : ∀ j, ∀ h : f j ≠ [], (f j).getLast h ≠ 0 := by
    intro j h; simp [f]
  let r : ℕ → ℕ := fun j => Nat.ofDigits 10 (f j)
  have hrd : ∀ j, Nat.digits 10 (r j) = List.replicate (j + 1) 0 ++ [2] := fun j =>
    digits_fam _ (hf1 j) (hf2 j)
  have hr : Function.Injective r := fam_inj f (by
    intro i j h; simpa [f] using congrArg List.length h) hf1 hf2
  have hrpos : ∀ j, 0 < r j := by
    intro j
    rcases Nat.eq_zero_or_pos (r j) with h | h
    · have := hrd j; rw [h] at this; simp at this
    · exact h
  have hr10 : ∀ j, r j % 10 = 0 := by
    intro j
    simp only [r, f, List.replicate_succ, List.cons_append, Nat.ofDigits_cons]
    omega
  have hrP : ∀ j, 0 < r j ∧ admissible (r j) := by
    intro j
    refine ⟨hrpos j, by rw [hr10]; omega, ?_⟩
    rw [hrd, List.reverse_append, List.reverse_replicate, List.reverse_singleton,
      List.singleton_append, List.replicate_succ, List.isChain_cons_cons, ← List.replicate_succ]
    exact ⟨by unfold digitStep; omega,
      List.isChain_replicate_of_rel _ (by unfold digitStep; omega)⟩
  have hfr : ∀ j, firstDigit (r j) = 2 := by
    intro j; simp only [firstDigit, hrd, List.reverse_append, List.reverse_replicate,
      List.reverse_singleton, List.singleton_append]; rfl
  have hlr : ∀ j, lastDigit (r j) = 0 := by
    intro j; simp only [lastDigit, hrd]; rfl
  have hld : ∀ m, 0 < m → lastDigit m = m % 10 := by
    intro m hm
    unfold lastDigit
    rw [Nat.digits_def' (by norm_num) hm]
    rfl
  let Q : ℕ → Prop := fun x => lastDigit x ≠ 1
  have hQ0 : Q ((state 0).2) := by simp [Q, state, lastDigit]
  have hPQ : ∀ m, (0 < m ∧ admissible m) → Q m := by
    intro m hm
    simp only [Q]; rw [hld m hm.1]; exact hm.2.1
  have hrF : ∀ x j, Q x → follows x (r j) := by
    intro x j hx; unfold follows digitStep; rw [hfr]; simp only [Q] at hx; omega
  have hG := G_ne hc hp Q hQ0 hPQ r hr hrP hrF
  have hne := fun n => (hG n).2
  have ha0 : a 0 = 0 := rfl
  have hbad : ∀ m, 0 < m → ((0 < m ∧ admissible m) ↔ ¬ (m % 10 = 1 ∨ ∃ d e : ℕ,
      [d, e] <:+: (Nat.digits 10 m).reverse ∧ d % 2 = 1 ∧ d ≤ e)) := by
    intro m hm
    unfold admissible
    rw [chain_iff]
    constructor
    · rintro ⟨_, h1', h⟩ (h1 | ⟨p, d, h1, h2, h3⟩)
      · exact h1' h1
      · have := h p d h1; unfold digitStep at this; omega
    · intro hb
      push_neg at hb
      refine ⟨hm, hb.1, fun x y hxy => ?_⟩
      unfold digitStep
      intro hy
      exact hb.2 x y hxy hy
  intro m
  unfold inEntry
  constructor
  · intro h
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact absurd ⟨0, ha0⟩ h
      · exact hm
    refine ⟨hm, ?_⟩
    by_contra hni
    rw [← hbad m hm] at hni
    apply h
    obtain ⟨n, hn⟩ := G_fam (c := fun n => a (n + 1)) hc hu hp hne r hr hrP
      (by intro j; simp [state]; exact (hrpos j).ne') (fun n j => hrF _ j (hG n).1) m hni
      (by simp [state]; omega) (by
        intro j
        unfold follows digitStep
        rw [hlr]
        omega)
    exact ⟨n + 1, hn⟩
  · rintro ⟨hm, hb⟩ ⟨n, rfl⟩
    rcases n with _ | n
    · simp [ha0] at hm
    · exact (hbad _ hm).1 (G_spec hc n (hne n)).1 hb
