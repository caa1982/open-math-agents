import OMAStatements.S_oeis_a382623
import Mathlib

open OMA.S_oeis_a382623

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

def RR (x y : ℕ) : Prop := Even y → x > y

theorem good_iff : ∀ L : List ℕ, Good L ↔ L.IsChain RR
  | [] => by simp [Good]
  | [a] => by simp [Good]
  | a :: b :: t => by
    rw [List.isChain_cons_cons, ← good_iff (b :: t)]
    constructor
    · intro h
      refine ⟨fun hb => h 0 (by simp) hb, fun i hi he => ?_⟩
      have := h (i + 1) (by simp at hi ⊢; omega) (by simpa using he)
      simpa using this
    · rintro ⟨h0, h⟩ i hi he
      rcases i with _ | i
      · exact h0 he
      · have := h i (by simp at hi ⊢; omega) (by simpa using he)
        simpa using this

theorem S_succ (k : ℕ) : (terms (k + 1)).reverse.flatMap ds =
    (terms k).reverse.flatMap ds ++ ds (next (terms k)) := by
  show (next (terms k) :: terms k).reverse.flatMap ds = _
  rw [List.reverse_cons, List.flatMap_append]
  simp

theorem ds_ne (m : ℕ) (hm : 0 < m) : ds m ≠ [] := by
  unfold ds; simpa using Nat.digits_ne_nil_iff_ne_zero.2 (show m ≠ 0 by omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a382623.main := by
  let f : ℕ → List ℕ := fun j => List.replicate (j + 1) 9
  have hf1 : ∀ j, ∀ l ∈ f j, l < 10 := by
    intro j l hl; simp only [f, List.mem_replicate] at hl; omega
  have hf2 : ∀ j, ∀ h : f j ≠ [], (f j).getLast h ≠ 0 := by
    intro j h; simp [f]
  let r : ℕ → ℕ := fun j => Nat.ofDigits 10 (f j)
  have hrd : ∀ j, ds (r j) = List.replicate (j + 1) 9 := fun j => by
    unfold ds; rw [digits_fam _ (hf1 j) (hf2 j)]; simp [f]
  have hr : Function.Injective r := fam_inj f (by
    intro i j h; simpa [f] using congrArg List.length h) hf1 hf2
  have hrpos : ∀ j, 0 < r j := by
    intro j
    rcases Nat.eq_zero_or_pos (r j) with h | h
    · have := hrd j; rw [h] at this; simp [ds] at this
    · exact h
  let P : ℕ → Prop := fun m => 0 < m ∧ (ds m).IsChain RR
  let F : ℕ → ℕ → Prop := fun x m => ∀ d ∈ (ds x).getLast?, ∀ e ∈ (ds m).head?, RR d e
  have hrP : ∀ j, P (r j) := by
    intro j
    refine ⟨hrpos j, ?_⟩
    rw [hrd]
    exact List.isChain_replicate_of_rel _ (by unfold RR; intro h; exact absurd h (by decide))
  have hrF : ∀ x j, True → F x (r j) := by
    intro x j _ d _ e he
    rw [hrd] at he
    simp [List.replicate_succ] at he
    subst he
    unfold RR; intro h; exact absurd h (by decide)
  -- the candidate set, given the invariant
  have hset : ∀ k, (((terms k).reverse.flatMap ds).IsChain RR ∧
      ((terms k).reverse.flatMap ds).getLast? = (ds ((terms k).headD 0)).getLast?) →
      ∀ m, 0 < m → (Good ((terms k).reverse.flatMap ds ++ ds m) ↔
        (ds m).IsChain RR ∧ F ((terms k).headD 0) m) := by
    intro k ⟨h1, h2⟩ m hm
    rw [good_iff, List.isChain_append, h2]
    simp only [F, h1, true_and]
  have hJ : ∀ k, ((terms k).reverse.flatMap ds).IsChain RR ∧
      ((terms k).reverse.flatMap ds).getLast? = (ds ((terms k).headD 0)).getLast? := by
    intro k
    induction k with
    | zero =>
      simp [ds, terms]
    | succ k ih =>
      have hnemp : ∃ m, 0 < m ∧ m ∉ terms k ∧
          Good ((terms k).reverse.flatMap ds ++ ds m) := by
        obtain ⟨x, ⟨j, rfl⟩, hj⟩ :=
          (Set.infinite_range_of_injective hr).exists_notMem_finset (terms k).toFinset
        refine ⟨r j, hrpos j, by simpa using hj, ?_⟩
        rw [hset k ih _ (hrpos j)]
        exact ⟨(hrP j).2, hrF _ j trivial⟩
      have hmem := Nat.sInf_mem hnemp
      have hc0 : 0 < next (terms k) := hmem.1
      rw [S_succ]
      refine ⟨(good_iff _).1 hmem.2.2, ?_⟩
      rw [List.getLast?_append_of_ne_nil _ (ds_ne _ hc0)]
      rfl
  have hc : ∀ k, next (terms k) = sInf {m | P m ∧ m ∉ (terms k).toFinset ∧
      F ((terms k).headD 0) m} := by
    intro k
    unfold next
    congr 1
    ext m
    simp only [Set.mem_setOf_eq, List.mem_toFinset, P]
    constructor
    · rintro ⟨hm, hnot, hg⟩
      rw [hset k (hJ k) m hm] at hg
      exact ⟨⟨hm, hg.1⟩, hnot, hg.2⟩
    · rintro ⟨⟨hm, hch⟩, hnot, hF⟩
      exact ⟨hm, hnot, (hset k (hJ k) m hm).2 ⟨hch, hF⟩⟩
  have hu : ∀ k, (terms (k + 1)).toFinset = insert (next (terms k)) (terms k).toFinset := by
    intro k; show (next (terms k) :: terms k).toFinset = _; simp
  have hp : ∀ k, (terms (k + 1)).headD 0 = next (terms k) := fun k => rfl
  have hne := fun n =>
    (G_ne hc hp (fun _ => True) trivial (fun _ _ => trivial) r hr hrP hrF n).2
  have hInB : ∀ m, InB m ↔ ¬ Good (ds m) := by
    intro m; unfold InB Good; push_neg; rfl
  have ha1 : a 1 = 1 := rfl
  have hak : ∀ k, a (k + 2) = next (terms k) := fun k => rfl
  have h1good : Good (ds 1) := by rw [good_iff]; simp [ds]
  have hu0 : ∀ x, x ∈ (terms 0).toFinset ↔ x = 1 := by intro x; simp [terms]
  intro m hm
  rw [hInB]
  constructor
  · intro h hg
    apply h
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · exact ⟨1, le_rfl, by rw [ha1]; omega⟩
    obtain ⟨k, hk⟩ := G_fam hc hu hp hne r hr hrP
      (by intro j hj; rw [hu0] at hj; have := hrd j; rw [hj] at this
          simp [ds, List.replicate_succ] at this)
      (fun n j => hrF _ j trivial) m ⟨by omega, (good_iff _).1 hg⟩
      (by rw [hu0]; omega) (by
        intro j d hd e he
        rw [hrd] at hd
        simp [List.getLast?_replicate] at hd
        subst hd
        have hfm : e ∈ Nat.digits 10 m := by
          unfold ds at he
          rw [List.head?_reverse] at he
          exact List.mem_of_getLast? he
        have := dig_lt _ _ hfm
        unfold RR
        rintro ⟨t, ht⟩
        omega)
    exact ⟨k + 2, by omega, by rw [hak]; exact hk⟩
  · rintro hg ⟨n, hn, rfl⟩
    rcases n with _ | _ | k
    · omega
    · exact hg (by rw [ha1]; exact h1good)
    · rw [show k + 1 + 1 = k + 2 by ring, hak] at hg
      exact hg ((good_iff _).2 (G_spec hc k (hne k)).1.2)
