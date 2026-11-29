import OMAStatements.S_mo_268901
import Mathlib

open OMA.S_mo_268901

theorem mo268_red (M P : ℕ) (hP : 1 ≤ P) (h0 : Nat.fib P % M = 0) (h1 : Nat.fib (P + 1) % M = 1) :
    ∀ i, 1 ≤ i → ∃ i', 1 ≤ i' ∧ i' ≤ P ∧ Nat.fib i % M = Nat.fib i' % M := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases hiP : i ≤ P
    · exact ⟨i, hi, hiP, rfl⟩
    · obtain ⟨n, rfl⟩ : ∃ n, i = P + n + 1 := ⟨i - P - 1, by omega⟩
      obtain ⟨i', h1', h2', h3'⟩ := ih (n + 1) (by omega) (by omega)
      refine ⟨i', h1', h2', ?_⟩
      rw [← h3', Nat.fib_add, Nat.add_mod, Nat.mul_mod, h0, Nat.mul_mod (Nat.fib (P + 1)), h1]
      simp

theorem mo268_gen (a b P : ℕ) (R L U : List ℕ) (hP : 1 ≤ P) (h0 : Nat.fib P % (a * b) = 0)
    (h1 : Nat.fib (P + 1) % (a * b) = 1)
    (hL : (List.range' 1 P).map (fun i => Nat.fib i % (a * b)) = L)
    (hLU : L.all (fun x => U.contains x) = true) (hUL : U.all (fun x => L.contains x) = true)
    (C1 : U.all (fun u => U.all (fun v => (u + v) % b != 0 || (u + v) % a == 0)) = true)
    (C2 : U.all (fun u => U.all (fun v => (u + v) % a != 0 || R.contains ((u + v) % b))) = true)
    (C3 : R.all (fun r => U.any (fun u => U.any (fun v => (u + v) % a == 0 && (u + v) % b == r))) = true) :
    remainderProperty a b R := by
  have red := mo268_red (a * b) P hP h0 h1
  have memU : ∀ i, 1 ≤ i → Nat.fib i % (a * b) ∈ U := by
    intro i hi
    obtain ⟨i', h1', h2', h3'⟩ := red i hi
    rw [h3']
    rw [List.all_eq_true] at hLU
    have : Nat.fib i' % (a * b) ∈ L := by
      rw [← hL, List.mem_map]
      exact ⟨i', List.mem_range'_1.2 ⟨h1', by omega⟩, rfl⟩
    simpa using hLU _ this
  have memL : ∀ u ∈ U, ∃ i, 1 ≤ i ∧ Nat.fib i % (a * b) = u := by
    intro u hu
    rw [List.all_eq_true] at hUL
    have := hUL u hu
    simp only [List.contains_iff_mem] at this
    rw [← hL, List.mem_map] at this
    obtain ⟨i, hi, rfl⟩ := this
    exact ⟨i, (List.mem_range'_1.1 hi).1, rfl⟩
  have modb : ∀ x, x % (a * b) % b = x % b := fun x => Nat.mod_mod_of_dvd x (dvd_mul_left b a)
  have moda : ∀ x, x % (a * b) % a = x % a := fun x => Nat.mod_mod_of_dvd x (dvd_mul_right a b)
  have key : ∀ i j, (Nat.fib i + Nat.fib j) % (a * b) =
      (Nat.fib i % (a * b) + Nat.fib j % (a * b)) % (a * b) := fun i j => Nat.add_mod _ _ _
  rw [List.all_eq_true] at C1 C2 C3
  refine ⟨?_, ?_⟩
  · intro i j hi hj hb
    have hc := C1 _ (memU i hi)
    rw [List.all_eq_true] at hc
    have hc := hc _ (memU j hj)
    rw [Nat.dvd_iff_mod_eq_zero] at hb ⊢
    rw [← modb, key, modb] at hb
    rw [← moda, key, moda]
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
    tauto
  · intro r
    constructor
    · intro hr
      have hc := C3 r hr
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨u, hu, v, hv, h1, h2⟩ := hc
      obtain ⟨i, hi, rfl⟩ := memL u hu
      obtain ⟨j, hj, rfl⟩ := memL v hv
      refine ⟨i, j, hi, hj, ?_, ?_⟩
      · rw [Nat.dvd_iff_mod_eq_zero, ← moda, key, moda]; exact h1
      · rw [← modb, key, modb]; exact h2
    · rintro ⟨i, j, hi, hj, hd, rfl⟩
      have hc := C2 _ (memU i hi)
      rw [List.all_eq_true] at hc
      have hc := hc _ (memU j hj)
      rw [Nat.dvd_iff_mod_eq_zero, ← moda, key, moda] at hd
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at hc
      rw [← modb, key, modb]
      tauto

theorem mo268_L79 : (List.range' 1 78).map (fun i => Nat.fib i % (79 * 859)) =
    [1,  1,  2,  3,  5,  8,  13,  21,  34,  55,  89,  144,  233,  377,  610,  987,  1597,  2584,  4181,  6765,  10946,  17711,  28657,  46368,  7164,  53532,  60696,  46367,  39202,  17708,  56910,  6757,  63667,  2563,  66230,  932,  67162,  233,  67395,  67628,  67162,  66929,  66230,  65298,  63667,  61104,  56910,  50153,  39202,  21494,  60696,  14329,  7164,  21493,  28657,  50150,  10946,  61096,  4181,  65277,  1597,  66874,  610,  67484,  233,  67717,  89,  67806,  34,  67840,  13,  67853,  5,  67858,  2,  67860,  1,  0] := by
  decide +kernel

theorem mo268_R79 : remainderProperty 79 859 [0, 65, 385, 490, 491, 621, 624, 764, 846] :=
  mo268_gen 79 859 78 _ _ [0,  1,  2,  3,  5,  8,  13,  21,  34,  55,  89,  144,  233,  377,  610,  932,  987,  1597,  2563,  2584,  4181,  6757,  6765,  7164,  10946,  14329,  17708,  17711,  21493,  21494,  28657,  39202,  46367,  46368,  50150,  50153,  53532,  56910,  60696,  61096,  61104,  63667,  65277,  65298,  66230,  66874,  66929,  67162,  67395,  67484,  67628,  67717,  67806,  67840,  67853,  67858,  67860] (by norm_num) (by norm_num)
    (by norm_num) mo268_L79 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem mo268_L139 : (List.range' 1 46).map (fun i => Nat.fib i % (139 * 461)) =
    [1,  1,  2,  3,  5,  8,  13,  21,  34,  55,  89,  144,  233,  377,  610,  987,  1597,  2584,  4181,  6765,  10946,  17711,  28657,  46368,  10946,  57314,  4181,  61495,  1597,  63092,  610,  63702,  233,  63935,  89,  64024,  34,  64058,  13,  64071,  5,  64076,  2,  64078,  1,  0] := by
  decide +kernel

theorem mo268_R139 : remainderProperty 139 461 [0, 322] :=
  mo268_gen 139 461 46 _ _ [0,  1,  2,  3,  5,  8,  13,  21,  34,  55,  89,  144,  233,  377,  610,  987,  1597,  2584,  4181,  6765,  10946,  17711,  28657,  46368,  57314,  61495,  63092,  63702,  63935,  64024,  64058,  64071,  64076,  64078] (by norm_num) (by norm_num)
    (by norm_num) mo268_L139 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem mo268_L229 : (List.range' 1 114).map (fun i => Nat.fib i % (229 * 95419)) =
    [1,  1,  2,  3,  5,  8,  13,  21,  34,  55,  89,  144,  233,  377,  610,  987,  1597,  2584,  4181,  6765,  10946,  17711,  28657,  46368,  75025,  121393,  196418,  317811,  514229,  832040,  1346269,  2178309,  3524578,  5702887,  9227465,  14930352,  2306866,  17237218,  19544084,  14930351,  12623484,  5702884,  18326368,  2178301,  20504669,  832019,  21336688,  317756,  21654444,  121249,  21775693,  45991,  21821684,  16724,  21838408,  4181,  21842589,  21846770,  21838408,  21834227,  21821684,  21804960,  21775693,  21729702,  21654444,  21533195,  21336688,  21018932,  20504669,  19672650,  18326368,  16148067,  12623484,  6920600,  19544084,  4613733,  2306866,  6920599,  9227465,  16148064,  3524578,  19672642,  1346269,  21018911,  514229,  21533140,  196418,  21729558,  75025,  21804583,  28657,  21833240,  10946,  21844186,  4181,  21848367,  1597,  21849964,  610,  21850574,  233,  21850807,  89,  21850896,  34,  21850930,  13,  21850943,  5,  21850948,  2,  21850950,  1,  0] := by
  decide +kernel

theorem mo268_R229 : remainderProperty 229 95419 [0, 30369, 40016, 46892, 57264] :=
  mo268_gen 229 95419 114 _ _ [0,  1,  2,  3,  5,  8,  13,  21,  34,  55,  89,  144,  233,  377,  610,  987,  1597,  2584,  4181,  6765,  10946,  16724,  17711,  28657,  45991,  46368,  75025,  121249,  121393,  196418,  317756,  317811,  514229,  832019,  832040,  1346269,  2178301,  2178309,  2306866,  3524578,  4613733,  5702884,  5702887,  6920599,  6920600,  9227465,  12623484,  14930351,  14930352,  16148064,  16148067,  17237218,  18326368,  19544084,  19672642,  19672650,  20504669,  21018911,  21018932,  21336688,  21533140,  21533195,  21654444,  21729558,  21729702,  21775693,  21804583,  21804960,  21821684,  21833240,  21834227,  21838408,  21842589,  21844186,  21846770,  21848367,  21849964,  21850574,  21850807,  21850896,  21850930,  21850943,  21850948,  21850950] (by norm_num) (by norm_num)
    (by norm_num) mo268_L229 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem mo268_L263 : (List.range' 1 176).map (fun i => Nat.fib i % (263 * 967)) =
    [1,  1,  2,  3,  5,  8,  13,  21,  34,  55,  89,  144,  233,  377,  610,  987,  1597,  2584,  4181,  6765,  10946,  17711,  28657,  46368,  75025,  121393,  196418,  63490,  5587,  69077,  74664,  143741,  218405,  107825,  71909,  179734,  251643,  177056,  174378,  97113,  17170,  114283,  131453,  245736,  122868,  114283,  237151,  97113,  79943,  177056,  2678,  179734,  182412,  107825,  35916,  143741,  179657,  69077,  248734,  63490,  57903,  121393,  179296,  46368,  225664,  17711,  243375,  6765,  250140,  2584,  252724,  987,  253711,  377,  254088,  144,  254232,  55,  254287,  21,  254308,  8,  254316,  3,  254319,  1,  254320,  0,  254320,  254320,  254319,  254318,  254316,  254313,  254308,  254300,  254287,  254266,  254232,  254177,  254088,  253944,  253711,  253334,  252724,  251737,  250140,  247556,  243375,  236610,  225664,  207953,  179296,  132928,  57903,  190831,  248734,  185244,  179657,  110580,  35916,  146496,  182412,  74587,  2678,  77265,  79943,  157208,  237151,  140038,  122868,  8585,  131453,  140038,  17170,  157208,  174378,  77265,  251643,  74587,  71909,  146496,  218405,  110580,  74664,  185244,  5587,  190831,  196418,  132928,  75025,  207953,  28657,  236610,  10946,  247556,  4181,  251737,  1597,  253334,  610,  253944,  233,  254177,  89,  254266,  34,  254300,  13,  254313,  5,  254318,  2,  254320,  1,  0] := by
  decide +kernel

theorem mo268_R263 : remainderProperty 263 967 [0, 474, 493] :=
  mo268_gen 263 967 176 _ _ [0,  1,  2,  3,  5,  8,  13,  21,  34,  55,  89,  144,  233,  377,  610,  987,  1597,  2584,  2678,  4181,  5587,  6765,  8585,  10946,  17170,  17711,  28657,  35916,  46368,  57903,  63490,  69077,  71909,  74587,  74664,  75025,  77265,  79943,  97113,  107825,  110580,  114283,  121393,  122868,  131453,  132928,  140038,  143741,  146496,  157208,  174378,  177056,  179296,  179657,  179734,  182412,  185244,  190831,  196418,  207953,  218405,  225664,  236610,  237151,  243375,  245736,  247556,  248734,  250140,  251643,  251737,  252724,  253334,  253711,  253944,  254088,  254177,  254232,  254266,  254287,  254300,  254308,  254313,  254316,  254318,  254319,  254320] (by norm_num) (by norm_num)
    (by norm_num) mo268_L263 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem OMA.solution : type_of% @OMA.S_mo_268901.main :=
  ⟨mo268_R79, mo268_R139, mo268_R229, mo268_R263⟩
