import OMAStatements.S_oeis_a250917
import Mathlib

open OMA.S_oeis_a250917
open PowerSeries

namespace P250917

theorem nC (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : PowerSeries ℚ) = C (OfNat.ofNat n : ℚ) :=
  (map_ofNat C n).symm

theorem cXd (F : PowerSeries ℚ) (k : ℕ) : coeff k (X * d⁄dX ℚ F) = coeff k F * k := by
  rcases k with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem ne_of_cc (p : PowerSeries ℚ) (h : constantCoeff p ≠ 0) : p ≠ 0 := by
  intro h0; rw [h0, map_zero] at h; exact h rfl

set_option maxHeartbeats 4000000 in
theorem ode (G S : PowerSeries ℚ) (hG : ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) * d⁄dX ℚ G = ((2 : ℚ⟦X⟧) * X ^ 2 * S + (-12 : ℚ⟦X⟧) * X ^ 2 + (-7 : ℚ⟦X⟧) * X * S + (11 : ℚ⟦X⟧) * X + (2 : ℚ⟦X⟧) * S + (-2 : ℚ⟦X⟧)) * G) (hS : (1 - 4 * X) * d⁄dX ℚ S = -(2 * S)) (hSS : S ^ 2 = 1 - 4 * X) :
    (24 * X ^ 5 + 24 * X ^ 4 - 21 * X ^ 3 - 48 * X ^ 2 - 54 * X + 48) * (X * d⁄dX ℚ G) + (84 * X ^ 5 - 186 * X ^ 4 - 181 * X ^ 3 - 64 * X ^ 2 + 165 * X - 100) * (X * d⁄dX ℚ (X * d⁄dX ℚ G)) + (84 * X ^ 5 - 342 * X ^ 4 + 102 * X ^ 3 + 210 * X ^ 2 - 175 * X + 70) * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ G))) + (24 * X ^ 5 - 168 * X ^ 4 + 113 * X ^ 3 - 111 * X ^ 2 + 75 * X - 20) * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ G)))) + (-36 * X ^ 4 - 9 * X ^ 3 + 12 * X ^ 2 - 11 * X + 2) * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ G))))) + (-4 * X ^ 3 + X ^ 2) * (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ G)))))) = 0 := by
  have h1 : ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) ^ 1 * (1 - 4 * X) ^ 0 * (d⁄dX ℚ G) = ((2 : ℚ⟦X⟧) * X ^ 2 * S + (-12 : ℚ⟦X⟧) * X ^ 2 + (-7 : ℚ⟦X⟧) * X * S + (11 : ℚ⟦X⟧) * X + (2 : ℚ⟦X⟧) * S + (-2 : ℚ⟦X⟧)) * G := by linear_combination hG
  have d1 := congrArg (d⁄dX ℚ) h1
  try simp only [nC, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, derivative_C, smul_eq_mul,
    nsmul_eq_mul, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, mul_one, mul_zero, add_zero,
    zero_add, sub_zero, neg_zero, map_zero] at d1
  try simp only [map_ofNat] at d1
  try push_cast at d1
  have h2 : ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) ^ 2 * (1 - 4 * X) ^ 1 * (d⁄dX ℚ (d⁄dX ℚ G)) = ((-96 : ℚ⟦X⟧) * X ^ 6 * S + (832 : ℚ⟦X⟧) * X ^ 6 + (792 : ℚ⟦X⟧) * X ^ 5 * S + (-2400 : ℚ⟦X⟧) * X ^ 5 + (-1376 : ℚ⟦X⟧) * X ^ 4 * S + (3060 : ℚ⟦X⟧) * X ^ 4 + (1184 : ℚ⟦X⟧) * X ^ 3 * S + (-2028 : ℚ⟦X⟧) * X ^ 3 + (-510 : ℚ⟦X⟧) * X ^ 2 * S + (702 : ℚ⟦X⟧) * X ^ 2 + (104 : ℚ⟦X⟧) * X * S + (-120 : ℚ⟦X⟧) * X + (-8 : ℚ⟦X⟧) * S + (8 : ℚ⟦X⟧)) * G := by
    linear_combination ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) * (1 - 4 * X) * d1 + (1 - 4 * X) * ((2 : ℚ⟦X⟧) * X ^ 2 * S + (-12 : ℚ⟦X⟧) * X ^ 2 + (-7 : ℚ⟦X⟧) * X * S + (11 : ℚ⟦X⟧) * X + (2 : ℚ⟦X⟧) * S + (-2 : ℚ⟦X⟧)) * hG + ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) * ((2 : ℚ⟦X⟧) * X ^ 2 + (-7 : ℚ⟦X⟧) * X + (2 : ℚ⟦X⟧)) * G * hS - ((128 : ℚ⟦X⟧) * X ^ 4 + (-56 : ℚ⟦X⟧) * X ^ 3 + (6 : ℚ⟦X⟧) * X ^ 2) * h1 + ((-16 : ℚ⟦X⟧) * X ^ 5 + (116 : ℚ⟦X⟧) * X ^ 4 + (-256 : ℚ⟦X⟧) * X ^ 3 + (169 : ℚ⟦X⟧) * X ^ 2 + (-44 : ℚ⟦X⟧) * X + (4 : ℚ⟦X⟧)) * G * hSS
  have d2 := congrArg (d⁄dX ℚ) h2
  try simp only [nC, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, derivative_C, smul_eq_mul,
    nsmul_eq_mul, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, mul_one, mul_zero, add_zero,
    zero_add, sub_zero, neg_zero, map_zero] at d2
  try simp only [map_ofNat] at d2
  try push_cast at d2
  have h3 : ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) ^ 3 * (1 - 4 * X) ^ 2 * (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G))) = ((7680 : ℚ⟦X⟧) * X ^ 10 * S + (-82944 : ℚ⟦X⟧) * X ^ 10 + (-101888 : ℚ⟦X⟧) * X ^ 9 * S + (404736 : ℚ⟦X⟧) * X ^ 9 + (314208 : ℚ⟦X⟧) * X ^ 8 * S + (-901440 : ℚ⟦X⟧) * X ^ 8 + (-502704 : ℚ⟦X⟧) * X ^ 7 * S + (1150128 : ℚ⟦X⟧) * X ^ 7 + (486912 : ℚ⟦X⟧) * X ^ 6 * S + (-941592 : ℚ⟦X⟧) * X ^ 6 + (-310572 : ℚ⟦X⟧) * X ^ 5 * S + (523268 : ℚ⟦X⟧) * X ^ 5 + (134016 : ℚ⟦X⟧) * X ^ 4 * S + (-199576 : ℚ⟦X⟧) * X ^ 4 + (-38484 : ℚ⟦X⟧) * X ^ 3 * S + (51140 : ℚ⟦X⟧) * X ^ 3 + (6984 : ℚ⟦X⟧) * X ^ 2 * S + (-8360 : ℚ⟦X⟧) * X ^ 2 + (-720 : ℚ⟦X⟧) * X * S + (784 : ℚ⟦X⟧) * X + (32 : ℚ⟦X⟧) * S + (-32 : ℚ⟦X⟧)) * G := by
    linear_combination ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) * (1 - 4 * X) * d2 + (1 - 4 * X) * ((-96 : ℚ⟦X⟧) * X ^ 6 * S + (832 : ℚ⟦X⟧) * X ^ 6 + (792 : ℚ⟦X⟧) * X ^ 5 * S + (-2400 : ℚ⟦X⟧) * X ^ 5 + (-1376 : ℚ⟦X⟧) * X ^ 4 * S + (3060 : ℚ⟦X⟧) * X ^ 4 + (1184 : ℚ⟦X⟧) * X ^ 3 * S + (-2028 : ℚ⟦X⟧) * X ^ 3 + (-510 : ℚ⟦X⟧) * X ^ 2 * S + (702 : ℚ⟦X⟧) * X ^ 2 + (104 : ℚ⟦X⟧) * X * S + (-120 : ℚ⟦X⟧) * X + (-8 : ℚ⟦X⟧) * S + (8 : ℚ⟦X⟧)) * hG + ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) * ((-96 : ℚ⟦X⟧) * X ^ 6 + (792 : ℚ⟦X⟧) * X ^ 5 + (-1376 : ℚ⟦X⟧) * X ^ 4 + (1184 : ℚ⟦X⟧) * X ^ 3 + (-510 : ℚ⟦X⟧) * X ^ 2 + (104 : ℚ⟦X⟧) * X + (-8 : ℚ⟦X⟧)) * G * hS - ((288 : ℚ⟦X⟧) * X ^ 4 + (-120 : ℚ⟦X⟧) * X ^ 3 + (12 : ℚ⟦X⟧) * X ^ 2) * h2 + ((768 : ℚ⟦X⟧) * X ^ 9 + (-9216 : ℚ⟦X⟧) * X ^ 8 + (36208 : ℚ⟦X⟧) * X ^ 7 + (-62824 : ℚ⟦X⟧) * X ^ 6 + (61824 : ℚ⟦X⟧) * X ^ 5 + (-36644 : ℚ⟦X⟧) * X ^ 4 + (13202 : ℚ⟦X⟧) * X ^ 3 + (-2820 : ℚ⟦X⟧) * X ^ 2 + (328 : ℚ⟦X⟧) * X + (-16 : ℚ⟦X⟧)) * G * hSS
  have d3 := congrArg (d⁄dX ℚ) h3
  try simp only [nC, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, derivative_C, smul_eq_mul,
    nsmul_eq_mul, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, mul_one, mul_zero, add_zero,
    zero_add, sub_zero, neg_zero, map_zero] at d3
  try simp only [map_ofNat] at d3
  try push_cast at d3
  have h4 : ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) ^ 4 * (1 - 4 * X) ^ 3 * (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G)))) = ((-860160 : ℚ⟦X⟧) * X ^ 14 * S + (10862592 : ℚ⟦X⟧) * X ^ 14 + (15857664 : ℚ⟦X⟧) * X ^ 13 * S + (-74973184 : ℚ⟦X⟧) * X ^ 13 + (-70000128 : ℚ⟦X⟧) * X ^ 12 * S + (236959744 : ℚ⟦X⟧) * X ^ 12 + (162432640 : ℚ⟦X⟧) * X ^ 11 * S + (-441271296 : ℚ⟦X⟧) * X ^ 11 + (-237828992 : ℚ⟦X⟧) * X ^ 10 * S + (549767104 : ℚ⟦X⟧) * X ^ 10 + (241451584 : ℚ⟦X⟧) * X ^ 9 * S + (-490639168 : ℚ⟦X⟧) * X ^ 9 + (-178562560 : ℚ⟦X⟧) * X ^ 8 * S + (325489488 : ℚ⟦X⟧) * X ^ 8 + (98761376 : ℚ⟦X⟧) * X ^ 7 * S + (-163751104 : ℚ⟦X⟧) * X ^ 7 + (-41345584 : ℚ⟦X⟧) * X ^ 6 * S + (62945152 : ℚ⟦X⟧) * X ^ 6 + (13082480 : ℚ⟦X⟧) * X ^ 5 * S + (-18398208 : ℚ⟦X⟧) * X ^ 5 + (-3077896 : ℚ⟦X⟧) * X ^ 4 * S + (4014600 : ℚ⟦X⟧) * X ^ 4 + (520256 : ℚ⟦X⟧) * X ^ 3 * S + (-631488 : ℚ⟦X⟧) * X ^ 3 + (-59456 : ℚ⟦X⟧) * X ^ 2 * S + (67392 : ℚ⟦X⟧) * X ^ 2 + (4096 : ℚ⟦X⟧) * X * S + (-4352 : ℚ⟦X⟧) * X + (-128 : ℚ⟦X⟧) * S + (128 : ℚ⟦X⟧)) * G := by
    linear_combination ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) * (1 - 4 * X) * d3 + (1 - 4 * X) * ((7680 : ℚ⟦X⟧) * X ^ 10 * S + (-82944 : ℚ⟦X⟧) * X ^ 10 + (-101888 : ℚ⟦X⟧) * X ^ 9 * S + (404736 : ℚ⟦X⟧) * X ^ 9 + (314208 : ℚ⟦X⟧) * X ^ 8 * S + (-901440 : ℚ⟦X⟧) * X ^ 8 + (-502704 : ℚ⟦X⟧) * X ^ 7 * S + (1150128 : ℚ⟦X⟧) * X ^ 7 + (486912 : ℚ⟦X⟧) * X ^ 6 * S + (-941592 : ℚ⟦X⟧) * X ^ 6 + (-310572 : ℚ⟦X⟧) * X ^ 5 * S + (523268 : ℚ⟦X⟧) * X ^ 5 + (134016 : ℚ⟦X⟧) * X ^ 4 * S + (-199576 : ℚ⟦X⟧) * X ^ 4 + (-38484 : ℚ⟦X⟧) * X ^ 3 * S + (51140 : ℚ⟦X⟧) * X ^ 3 + (6984 : ℚ⟦X⟧) * X ^ 2 * S + (-8360 : ℚ⟦X⟧) * X ^ 2 + (-720 : ℚ⟦X⟧) * X * S + (784 : ℚ⟦X⟧) * X + (32 : ℚ⟦X⟧) * S + (-32 : ℚ⟦X⟧)) * hG + ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) * ((7680 : ℚ⟦X⟧) * X ^ 10 + (-101888 : ℚ⟦X⟧) * X ^ 9 + (314208 : ℚ⟦X⟧) * X ^ 8 + (-502704 : ℚ⟦X⟧) * X ^ 7 + (486912 : ℚ⟦X⟧) * X ^ 6 + (-310572 : ℚ⟦X⟧) * X ^ 5 + (134016 : ℚ⟦X⟧) * X ^ 4 + (-38484 : ℚ⟦X⟧) * X ^ 3 + (6984 : ℚ⟦X⟧) * X ^ 2 + (-720 : ℚ⟦X⟧) * X + (32 : ℚ⟦X⟧)) * G * hS - ((448 : ℚ⟦X⟧) * X ^ 4 + (-184 : ℚ⟦X⟧) * X ^ 3 + (18 : ℚ⟦X⟧) * X ^ 2) * h3 + ((-61440 : ℚ⟦X⟧) * X ^ 13 + (1045504 : ℚ⟦X⟧) * X ^ 12 + (-5685504 : ℚ⟦X⟧) * X ^ 11 + (14991552 : ℚ⟦X⟧) * X ^ 10 + (-23893312 : ℚ⟦X⟧) * X ^ 9 + (25260912 : ℚ⟦X⟧) * X ^ 8 + (-18698376 : ℚ⟦X⟧) * X ^ 7 + (9960756 : ℚ⟦X⟧) * X ^ 6 + (-3841776 : ℚ⟦X⟧) * X ^ 5 + (1060572 : ℚ⟦X⟧) * X ^ 4 + (-203584 : ℚ⟦X⟧) * X ^ 3 + (25728 : ℚ⟦X⟧) * X ^ 2 + (-1920 : ℚ⟦X⟧) * X + (64 : ℚ⟦X⟧)) * G * hSS
  have d4 := congrArg (d⁄dX ℚ) h4
  try simp only [nC, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, derivative_C, smul_eq_mul,
    nsmul_eq_mul, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, mul_one, mul_zero, add_zero,
    zero_add, sub_zero, neg_zero, map_zero] at d4
  try simp only [map_ofNat] at d4
  try push_cast at d4
  have h5 : ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) ^ 5 * (1 - 4 * X) ^ 4 * (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G))))) = ((123863040 : ℚ⟦X⟧) * X ^ 18 * S + (-1765539840 : ℚ⟦X⟧) * X ^ 18 + (-2936340480 : ℚ⟦X⟧) * X ^ 17 * S + (15794503680 : ℚ⟦X⟧) * X ^ 17 + (16862461952 : ℚ⟦X⟧) * X ^ 16 * S + (-64588677120 : ℚ⟦X⟧) * X ^ 16 + (-51164315648 : ℚ⟦X⟧) * X ^ 15 * S + (157469040640 : ℚ⟦X⟧) * X ^ 15 + (99539980800 : ℚ⟦X⟧) * X ^ 14 * S + (-261069806592 : ℚ⟦X⟧) * X ^ 14 + (-136918137600 : ℚ⟦X⟧) * X ^ 13 * S + (316447994112 : ℚ⟦X⟧) * X ^ 13 + (140738929920 : ℚ⟦X⟧) * X ^ 12 * S + (-292893918592 : ℚ⟦X⟧) * X ^ 12 + (-111894200640 : ℚ⟦X⟧) * X ^ 11 * S + (212852350272 : ℚ⟦X⟧) * X ^ 11 + (70340338400 : ℚ⟦X⟧) * X ^ 10 * S + (-123632581632 : ℚ⟦X⟧) * X ^ 10 + (-35428923440 : ℚ⟦X⟧) * X ^ 9 * S + (57993819056 : ℚ⟦X⟧) * X ^ 9 + (14389506240 : ℚ⟦X⟧) * X ^ 8 * S + (-22066330656 : ℚ⟦X⟧) * X ^ 8 + (-4714412240 : ℚ⟦X⟧) * X ^ 7 * S + (6802556976 : ℚ⟦X⟧) * X ^ 7 + (1238555360 : ℚ⟦X⟧) * X ^ 6 * S + (-1686871936 : ℚ⟦X⟧) * X ^ 6 + (-257395440 : ℚ⟦X⟧) * X ^ 5 * S + (331623216 : ℚ⟦X⟧) * X ^ 5 + (41323680 : ℚ⟦X⟧) * X ^ 4 * S + (-50446752 : ℚ⟦X⟧) * X ^ 4 + (-4932480 : ℚ⟦X⟧) * X ^ 3 * S + (5713792 : ℚ⟦X⟧) * X ^ 3 + (410880 : ℚ⟦X⟧) * X ^ 2 * S + (-452352 : ℚ⟦X⟧) * X ^ 2 + (-21248 : ℚ⟦X⟧) * X * S + (22272 : ℚ⟦X⟧) * X + (512 : ℚ⟦X⟧) * S + (-512 : ℚ⟦X⟧)) * G := by
    linear_combination ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) * (1 - 4 * X) * d4 + (1 - 4 * X) * ((-860160 : ℚ⟦X⟧) * X ^ 14 * S + (10862592 : ℚ⟦X⟧) * X ^ 14 + (15857664 : ℚ⟦X⟧) * X ^ 13 * S + (-74973184 : ℚ⟦X⟧) * X ^ 13 + (-70000128 : ℚ⟦X⟧) * X ^ 12 * S + (236959744 : ℚ⟦X⟧) * X ^ 12 + (162432640 : ℚ⟦X⟧) * X ^ 11 * S + (-441271296 : ℚ⟦X⟧) * X ^ 11 + (-237828992 : ℚ⟦X⟧) * X ^ 10 * S + (549767104 : ℚ⟦X⟧) * X ^ 10 + (241451584 : ℚ⟦X⟧) * X ^ 9 * S + (-490639168 : ℚ⟦X⟧) * X ^ 9 + (-178562560 : ℚ⟦X⟧) * X ^ 8 * S + (325489488 : ℚ⟦X⟧) * X ^ 8 + (98761376 : ℚ⟦X⟧) * X ^ 7 * S + (-163751104 : ℚ⟦X⟧) * X ^ 7 + (-41345584 : ℚ⟦X⟧) * X ^ 6 * S + (62945152 : ℚ⟦X⟧) * X ^ 6 + (13082480 : ℚ⟦X⟧) * X ^ 5 * S + (-18398208 : ℚ⟦X⟧) * X ^ 5 + (-3077896 : ℚ⟦X⟧) * X ^ 4 * S + (4014600 : ℚ⟦X⟧) * X ^ 4 + (520256 : ℚ⟦X⟧) * X ^ 3 * S + (-631488 : ℚ⟦X⟧) * X ^ 3 + (-59456 : ℚ⟦X⟧) * X ^ 2 * S + (67392 : ℚ⟦X⟧) * X ^ 2 + (4096 : ℚ⟦X⟧) * X * S + (-4352 : ℚ⟦X⟧) * X + (-128 : ℚ⟦X⟧) * S + (128 : ℚ⟦X⟧)) * hG + ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) * ((-860160 : ℚ⟦X⟧) * X ^ 14 + (15857664 : ℚ⟦X⟧) * X ^ 13 + (-70000128 : ℚ⟦X⟧) * X ^ 12 + (162432640 : ℚ⟦X⟧) * X ^ 11 + (-237828992 : ℚ⟦X⟧) * X ^ 10 + (241451584 : ℚ⟦X⟧) * X ^ 9 + (-178562560 : ℚ⟦X⟧) * X ^ 8 + (98761376 : ℚ⟦X⟧) * X ^ 7 + (-41345584 : ℚ⟦X⟧) * X ^ 6 + (13082480 : ℚ⟦X⟧) * X ^ 5 + (-3077896 : ℚ⟦X⟧) * X ^ 4 + (520256 : ℚ⟦X⟧) * X ^ 3 + (-59456 : ℚ⟦X⟧) * X ^ 2 + (4096 : ℚ⟦X⟧) * X + (-128 : ℚ⟦X⟧)) * G * hS - ((608 : ℚ⟦X⟧) * X ^ 4 + (-248 : ℚ⟦X⟧) * X ^ 3 + (24 : ℚ⟦X⟧) * X ^ 2) * h4 + ((6881280 : ℚ⟦X⟧) * X ^ 17 + (-152666112 : ℚ⟦X⟧) * X ^ 16 + (1048633344 : ℚ⟦X⟧) * X ^ 15 + (-3639050240 : ℚ⟦X⟧) * X ^ 14 + (7857328384 : ℚ⟦X⟧) * X ^ 13 + (-11642972288 : ℚ⟦X⟧) * X ^ 12 + (12564348160 : ℚ⟦X⟧) * X ^ 11 + (-10244399552 : ℚ⟦X⟧) * X ^ 10 + (6454947520 : ℚ⟦X⟧) * X ^ 9 + (-3183573120 : ℚ⟦X⟧) * X ^ 8 + (1234804080 : ℚ⟦X⟧) * X ^ 7 + (-375427296 : ℚ⟦X⟧) * X ^ 6 + (88416728 : ℚ⟦X⟧) * X ^ 5 + (-15776080 : ℚ⟦X⟧) * X ^ 4 + (2056256 : ℚ⟦X⟧) * X ^ 3 + (-184192 : ℚ⟦X⟧) * X ^ 2 + (10112 : ℚ⟦X⟧) * X + (-256 : ℚ⟦X⟧)) * G * hSS
  have d5 := congrArg (d⁄dX ℚ) h5
  try simp only [nC, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, derivative_C, smul_eq_mul,
    nsmul_eq_mul, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, mul_one, mul_zero, add_zero,
    zero_add, sub_zero, neg_zero, map_zero] at d5
  try simp only [map_ofNat] at d5
  try push_cast at d5
  have h6 : ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) ^ 6 * (1 - 4 * X) ^ 5 * (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G)))))) = ((-21799895040 : ℚ⟦X⟧) * X ^ 22 * S + (342947266560 : ℚ⟦X⟧) * X ^ 22 + (633305825280 : ℚ⟦X⟧) * X ^ 21 * S + (-3774905057280 : ℚ⟦X⟧) * X ^ 21 + (-4479158845440 : ℚ⟦X⟧) * X ^ 20 * S + (18939492696064 : ℚ⟦X⟧) * X ^ 20 + (16775010779136 : ℚ⟦X⟧) * X ^ 19 * S + (-56985938296832 : ℚ⟦X⟧) * X ^ 19 + (-40599687192576 : ℚ⟦X⟧) * X ^ 18 * S + (117549755121664 : ℚ⟦X⟧) * X ^ 18 + (70148281669632 : ℚ⟦X⟧) * X ^ 17 * S + (-179093223432192 : ℚ⟦X⟧) * X ^ 17 + (-91689867497472 : ℚ⟦X⟧) * X ^ 16 * S + (211032767579136 : ℚ⟦X⟧) * X ^ 16 + (94115117637632 : ℚ⟦X⟧) * X ^ 15 * S + (-198324478113792 : ℚ⟦X⟧) * X ^ 15 + (-77812816419840 : ℚ⟦X⟧) * X ^ 14 * S + (151834352805120 : ℚ⟦X⟧) * X ^ 14 + (52735767515520 : ℚ⟦X⟧) * X ^ 13 * S + (-96102578918400 : ℚ⟦X⟧) * X ^ 13 + (-29649557963392 : ℚ⟦X⟧) * X ^ 12 * S + (50795400422592 : ℚ⟦X⟧) * X ^ 12 + (13935977352192 : ℚ⟦X⟧) * X ^ 11 * S + (-22561220438976 : ℚ⟦X⟧) * X ^ 11 + (-5498586071712 : ℚ⟦X⟧) * X ^ 10 * S + (8446143252192 : ℚ⟦X⟧) * X ^ 10 + (1822652923520 : ℚ⟦X⟧) * X ^ 9 * S + (-2664878461440 : ℚ⟦X⟧) * X ^ 9 + (-506263219200 : ℚ⟦X⟧) * X ^ 8 * S + (706299639360 : ℚ⟦X⟧) * X ^ 8 + (117086114688 : ℚ⟦X⟧) * X ^ 7 * S + (-156159409728 : ℚ⟦X⟧) * X ^ 7 + (-22299965408 : ℚ⟦X⟧) * X ^ 6 * S + (28471433184 : ℚ⟦X⟧) * X ^ 6 + (3437943168 : ℚ⟦X⟧) * X ^ 5 * S + (-4206033024 : ℚ⟦X⟧) * X ^ 5 + (-418015104 : ℚ⟦X⟧) * X ^ 4 * S + (490412928 : ℚ⟦X⟧) * X ^ 4 + (38523904 : ℚ⟦X⟧) * X ^ 3 * S + (-43370496 : ℚ⟦X⟧) * X ^ 3 + (-2523648 : ℚ⟦X⟧) * X ^ 2 * S + (2728448 : ℚ⟦X⟧) * X ^ 2 + (104448 : ℚ⟦X⟧) * X * S + (-108544 : ℚ⟦X⟧) * X + (-2048 : ℚ⟦X⟧) * S + (2048 : ℚ⟦X⟧)) * G := by
    linear_combination ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) * (1 - 4 * X) * d5 + (1 - 4 * X) * ((123863040 : ℚ⟦X⟧) * X ^ 18 * S + (-1765539840 : ℚ⟦X⟧) * X ^ 18 + (-2936340480 : ℚ⟦X⟧) * X ^ 17 * S + (15794503680 : ℚ⟦X⟧) * X ^ 17 + (16862461952 : ℚ⟦X⟧) * X ^ 16 * S + (-64588677120 : ℚ⟦X⟧) * X ^ 16 + (-51164315648 : ℚ⟦X⟧) * X ^ 15 * S + (157469040640 : ℚ⟦X⟧) * X ^ 15 + (99539980800 : ℚ⟦X⟧) * X ^ 14 * S + (-261069806592 : ℚ⟦X⟧) * X ^ 14 + (-136918137600 : ℚ⟦X⟧) * X ^ 13 * S + (316447994112 : ℚ⟦X⟧) * X ^ 13 + (140738929920 : ℚ⟦X⟧) * X ^ 12 * S + (-292893918592 : ℚ⟦X⟧) * X ^ 12 + (-111894200640 : ℚ⟦X⟧) * X ^ 11 * S + (212852350272 : ℚ⟦X⟧) * X ^ 11 + (70340338400 : ℚ⟦X⟧) * X ^ 10 * S + (-123632581632 : ℚ⟦X⟧) * X ^ 10 + (-35428923440 : ℚ⟦X⟧) * X ^ 9 * S + (57993819056 : ℚ⟦X⟧) * X ^ 9 + (14389506240 : ℚ⟦X⟧) * X ^ 8 * S + (-22066330656 : ℚ⟦X⟧) * X ^ 8 + (-4714412240 : ℚ⟦X⟧) * X ^ 7 * S + (6802556976 : ℚ⟦X⟧) * X ^ 7 + (1238555360 : ℚ⟦X⟧) * X ^ 6 * S + (-1686871936 : ℚ⟦X⟧) * X ^ 6 + (-257395440 : ℚ⟦X⟧) * X ^ 5 * S + (331623216 : ℚ⟦X⟧) * X ^ 5 + (41323680 : ℚ⟦X⟧) * X ^ 4 * S + (-50446752 : ℚ⟦X⟧) * X ^ 4 + (-4932480 : ℚ⟦X⟧) * X ^ 3 * S + (5713792 : ℚ⟦X⟧) * X ^ 3 + (410880 : ℚ⟦X⟧) * X ^ 2 * S + (-452352 : ℚ⟦X⟧) * X ^ 2 + (-21248 : ℚ⟦X⟧) * X * S + (22272 : ℚ⟦X⟧) * X + (512 : ℚ⟦X⟧) * S + (-512 : ℚ⟦X⟧)) * hG + ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) * ((123863040 : ℚ⟦X⟧) * X ^ 18 + (-2936340480 : ℚ⟦X⟧) * X ^ 17 + (16862461952 : ℚ⟦X⟧) * X ^ 16 + (-51164315648 : ℚ⟦X⟧) * X ^ 15 + (99539980800 : ℚ⟦X⟧) * X ^ 14 + (-136918137600 : ℚ⟦X⟧) * X ^ 13 + (140738929920 : ℚ⟦X⟧) * X ^ 12 + (-111894200640 : ℚ⟦X⟧) * X ^ 11 + (70340338400 : ℚ⟦X⟧) * X ^ 10 + (-35428923440 : ℚ⟦X⟧) * X ^ 9 + (14389506240 : ℚ⟦X⟧) * X ^ 8 + (-4714412240 : ℚ⟦X⟧) * X ^ 7 + (1238555360 : ℚ⟦X⟧) * X ^ 6 + (-257395440 : ℚ⟦X⟧) * X ^ 5 + (41323680 : ℚ⟦X⟧) * X ^ 4 + (-4932480 : ℚ⟦X⟧) * X ^ 3 + (410880 : ℚ⟦X⟧) * X ^ 2 + (-21248 : ℚ⟦X⟧) * X + (512 : ℚ⟦X⟧)) * G * hS - ((768 : ℚ⟦X⟧) * X ^ 4 + (-312 : ℚ⟦X⟧) * X ^ 3 + (30 : ℚ⟦X⟧) * X ^ 2) * h5 + ((-990904320 : ℚ⟦X⟧) * X ^ 21 + (27206615040 : ℚ⟦X⟧) * X ^ 20 + (-224847855616 : ℚ⟦X⟧) * X ^ 19 + (959481217024 : ℚ⟦X⟧) * X ^ 18 + (-2590058926080 : ℚ⟦X⟧) * X ^ 17 + (4882734183424 : ℚ⟦X⟧) * X ^ 16 + (-6828883910656 : ℚ⟦X⟧) * X ^ 15 + (7370173528320 : ℚ⟦X⟧) * X ^ 14 + (-6304468950400 : ℚ⟦X⟧) * X ^ 13 + (4353532408960 : ℚ⟦X⟧) * X ^ 12 + (-2456877230400 : ℚ⟦X⟧) * X ^ 11 + (1141515013520 : ℚ⟦X⟧) * X ^ 10 + (-438041250560 : ℚ⟦X⟧) * X ^ 9 + (138711020400 : ℚ⟦X⟧) * X ^ 8 + (-36059607520 : ℚ⟦X⟧) * X ^ 7 + (7617212560 : ℚ⟦X⟧) * X ^ 6 + (-1285907520 : ℚ⟦X⟧) * X ^ 5 + (169130944 : ℚ⟦X⟧) * X ^ 4 + (-16669696 : ℚ⟦X⟧) * X ^ 3 + (1155840 : ℚ⟦X⟧) * X ^ 2 + (-50176 : ℚ⟦X⟧) * X + (1024 : ℚ⟦X⟧)) * G * hSS
  have key : (((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) ^ 6 * (1 - 4 * X) ^ 5) * (((216 : ℚ⟦X⟧) * X ^ 6 + (-708 : ℚ⟦X⟧) * X ^ 5) * (d⁄dX ℚ G) + ((504 : ℚ⟦X⟧) * X ^ 7 + (-2928 : ℚ⟦X⟧) * X ^ 6 + (657 : ℚ⟦X⟧) * X ^ 5) * (d⁄dX ℚ (d⁄dX ℚ G)) + ((228 : ℚ⟦X⟧) * X ^ 8 + (-2250 : ℚ⟦X⟧) * X ^ 7 + (195 : ℚ⟦X⟧) * X ^ 6 + (-66 : ℚ⟦X⟧) * X ^ 5) * (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G))) + ((24 : ℚ⟦X⟧) * X ^ 9 + (-528 : ℚ⟦X⟧) * X ^ 8 + (-237 : ℚ⟦X⟧) * X ^ 7 + (74 : ℚ⟦X⟧) * X ^ 6 + (-35 : ℚ⟦X⟧) * X ^ 5) * (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G)))) + ((-36 : ℚ⟦X⟧) * X ^ 9 + (-69 : ℚ⟦X⟧) * X ^ 8 + (27 : ℚ⟦X⟧) * X ^ 7 + (-11 : ℚ⟦X⟧) * X ^ 6 + (2 : ℚ⟦X⟧) * X ^ 5) * (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G))))) + ((-4 : ℚ⟦X⟧) * X ^ 9 + (1 : ℚ⟦X⟧) * X ^ 8) * (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G))))))) = 0 := by
    linear_combination ((216 : ℚ⟦X⟧) * X ^ 6 + (-708 : ℚ⟦X⟧) * X ^ 5) * ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) ^ 5 * (1 - 4 * X) ^ 5 * h1 + ((504 : ℚ⟦X⟧) * X ^ 7 + (-2928 : ℚ⟦X⟧) * X ^ 6 + (657 : ℚ⟦X⟧) * X ^ 5) * ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) ^ 4 * (1 - 4 * X) ^ 4 * h2 + ((228 : ℚ⟦X⟧) * X ^ 8 + (-2250 : ℚ⟦X⟧) * X ^ 7 + (195 : ℚ⟦X⟧) * X ^ 6 + (-66 : ℚ⟦X⟧) * X ^ 5) * ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) ^ 3 * (1 - 4 * X) ^ 3 * h3 + ((24 : ℚ⟦X⟧) * X ^ 9 + (-528 : ℚ⟦X⟧) * X ^ 8 + (-237 : ℚ⟦X⟧) * X ^ 7 + (74 : ℚ⟦X⟧) * X ^ 6 + (-35 : ℚ⟦X⟧) * X ^ 5) * ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) ^ 2 * (1 - 4 * X) ^ 2 * h4 + ((-36 : ℚ⟦X⟧) * X ^ 9 + (-69 : ℚ⟦X⟧) * X ^ 8 + (27 : ℚ⟦X⟧) * X ^ 7 + (-11 : ℚ⟦X⟧) * X ^ 6 + (2 : ℚ⟦X⟧) * X ^ 5) * ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) ^ 1 * (1 - 4 * X) ^ 1 * h5 + ((-4 : ℚ⟦X⟧) * X ^ 9 + (1 : ℚ⟦X⟧) * X ^ 8) * ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) ^ 0 * (1 - 4 * X) ^ 0 * h6
  have hne : (((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) ^ 6 * (1 - 4 * X) ^ 5 : PowerSeries ℚ) ≠ 0 := by
    rw [show ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) = X ^ 3 * (2 - 8 * X) by ring]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) (ne_of_cc _ (by simp [nC, constantCoeff_C])))) (pow_ne_zero _ (ne_of_cc _ (by simp [nC, constantCoeff_C])))
  have hE := (mul_eq_zero.mp key).resolve_left hne
  have th2 : X * d⁄dX ℚ (X * d⁄dX ℚ G) = 1 * X ^ 1 * (d⁄dX ℚ G) + 1 * X ^ 2 * (d⁄dX ℚ (d⁄dX ℚ G)) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul, map_add, map_mul, nC, derivative_C, Derivation.map_one_eq_zero, map_zero, mul_zero, add_zero, zero_mul, zero_add]
    try simp only [map_ofNat]
    ring
  have th3 : X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ G)) = 1 * X ^ 1 * (d⁄dX ℚ G) + 3 * X ^ 2 * (d⁄dX ℚ (d⁄dX ℚ G)) + 1 * X ^ 3 * (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G))) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul, th2, map_add, map_mul, nC, derivative_C, Derivation.map_one_eq_zero, map_zero, mul_zero, add_zero, zero_mul, zero_add]
    try simp only [map_ofNat]
    ring
  have th4 : X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ G))) = 1 * X ^ 1 * (d⁄dX ℚ G) + 7 * X ^ 2 * (d⁄dX ℚ (d⁄dX ℚ G)) + 6 * X ^ 3 * (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G))) + 1 * X ^ 4 * (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G)))) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul, th2, th3, map_add, map_mul, nC, derivative_C, Derivation.map_one_eq_zero, map_zero, mul_zero, add_zero, zero_mul, zero_add]
    try simp only [map_ofNat]
    ring
  have th5 : X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ G)))) = 1 * X ^ 1 * (d⁄dX ℚ G) + 15 * X ^ 2 * (d⁄dX ℚ (d⁄dX ℚ G)) + 25 * X ^ 3 * (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G))) + 10 * X ^ 4 * (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G)))) + 1 * X ^ 5 * (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G))))) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul, th2, th3, th4, map_add, map_mul, nC, derivative_C, Derivation.map_one_eq_zero, map_zero, mul_zero, add_zero, zero_mul, zero_add]
    try simp only [map_ofNat]
    ring
  have th6 : X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ (X * d⁄dX ℚ G))))) = 1 * X ^ 1 * (d⁄dX ℚ G) + 31 * X ^ 2 * (d⁄dX ℚ (d⁄dX ℚ G)) + 90 * X ^ 3 * (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G))) + 65 * X ^ 4 * (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G)))) + 15 * X ^ 5 * (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G))))) + 1 * X ^ 6 * (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ (d⁄dX ℚ G)))))) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul, th2, th3, th4, th5, map_add, map_mul, nC, derivative_C, Derivation.map_one_eq_zero, map_zero, mul_zero, add_zero, zero_mul, zero_add]
    try simp only [map_ofNat]
    ring
  rw [th6, th5, th4, th3, th2]
  linear_combination hE

lemma hS' (S : PowerSeries ℚ) (hSS : S ^ 2 = 1 - 4 * X) : (1 - 4 * X) * d⁄dX ℚ S = -(2 * S) := by
  have h1 := congrArg (d⁄dX ℚ) hSS
  try simp only [nC, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, derivative_C, smul_eq_mul,
    nsmul_eq_mul, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, mul_one, mul_zero, add_zero,
    zero_add, sub_zero, neg_zero, map_zero] at h1
  try simp only [map_ofNat] at h1
  try push_cast at h1
  have h2 : (2 : PowerSeries ℚ) * ((1 - 4 * X) * d⁄dX ℚ S + 2 * S) = 0 := by
    linear_combination (-(2 : PowerSeries ℚ) * d⁄dX ℚ S) * hSS + S * h1
  have hne : (2 : PowerSeries ℚ) ≠ 0 := ne_of_cc _ (by simp [nC, constantCoeff_C])
  linear_combination (mul_eq_zero.mp h2).resolve_left hne

set_option maxHeartbeats 4000000 in
lemma hU' (S c U : PowerSeries ℚ) (hSS : S ^ 2 = 1 - 4 * X) (hc : 2 * X * c = 1 - S) (hU : U = X * c ^ 3) :
    ((2 : ℚ⟦X⟧) * X ^ 3 + (-8 : ℚ⟦X⟧) * X ^ 4) * d⁄dX ℚ U = ((-2 : ℚ⟦X⟧) * X ^ 0 + (11 : ℚ⟦X⟧) * X ^ 1 + (-12 : ℚ⟦X⟧) * X ^ 2) + ((2 : ℚ⟦X⟧) * X ^ 0 + (-7 : ℚ⟦X⟧) * X ^ 1 + (2 : ℚ⟦X⟧) * X ^ 2) * S := by
  have hS := hS' S hSS
  have hU1 := congrArg (d⁄dX ℚ) hU
  try simp only [nC, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, derivative_C, smul_eq_mul,
    nsmul_eq_mul, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, mul_one, mul_zero, add_zero,
    zero_add, sub_zero, neg_zero, map_zero] at hU1
  try simp only [map_ofNat] at hU1
  try push_cast at hU1
  have hc1 := congrArg (d⁄dX ℚ) hc
  try simp only [nC, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, derivative_C, smul_eq_mul,
    nsmul_eq_mul, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, mul_one, mul_zero, add_zero,
    zero_add, sub_zero, neg_zero, map_zero] at hc1
  try simp only [map_ofNat] at hc1
  try push_cast at hc1
  have key : (-64 * X ^ 5 + 16 * X ^ 4) * (-8 * X ^ 4 * (d⁄dX ℚ U) + 2 * X ^ 3 * (d⁄dX ℚ U) - 2 * X ^ 2 * S + 12 * X ^ 2 + 7 * X * S - 11 * X - 2 * S + 2) = 0 := by
    linear_combination (32 * X ^ 6 * S - 192 * X ^ 6 - 40 * X ^ 5 * S + 144 * X ^ 5 + 8 * X ^ 4 * S - 24 * X ^ 4) * hSS + (-512 * X ^ 8 * c ^ 2 + 256 * X ^ 7 * c ^ 2 + 64 * X ^ 7 * c * S - 256 * X ^ 7 * c - 32 * X ^ 6 * c ^ 2 - 80 * X ^ 6 * c * S + 128 * X ^ 6 * c - 32 * X ^ 6 * S ^ 2 + 160 * X ^ 6 * S - 128 * X ^ 6 + 16 * X ^ 5 * c * S - 16 * X ^ 5 * c + 40 * X ^ 5 * S ^ 2 - 104 * X ^ 5 * S + 64 * X ^ 5 - 8 * X ^ 4 * S ^ 2 + 16 * X ^ 4 * S - 8 * X ^ 4) * hc + (192 * X ^ 8 * c ^ 2 - 48 * X ^ 7 * c ^ 2) * hS + (768 * X ^ 9 * c ^ 2 - 384 * X ^ 8 * c ^ 2 + 48 * X ^ 7 * c ^ 2) * hc1 + (512 * X ^ 9 - 256 * X ^ 8 + 32 * X ^ 7) * hU1
  have hM : (-64 * X ^ 5 + 16 * X ^ 4 : PowerSeries ℚ) ≠ 0 := by
    rw [show (-64 * X ^ 5 + 16 * X ^ 4 : PowerSeries ℚ) = X ^ 4 * (16 - 64 * X) by ring]
    exact mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) (ne_of_cc _ (by simp [nC, constantCoeff_C]))
  have := (mul_eq_zero.mp key).resolve_left hM
  linear_combination this

lemma fs (m p : ℕ) (h : p = m + 1) : (p.factorial : ℚ) = ((m : ℚ) + 1) * m.factorial := by
  subst h; rw [Nat.factorial_succ]; push_cast; ring

end P250917

theorem OMA.solution : type_of% @OMA.S_oeis_a250917.main := by
  intro S c U G hSS _ hc hU hG n hn
  have hU0 : constantCoeff U = 0 := by rw [hU]; simp
  have hs : HasSubst U := HasSubst.of_constantCoeff_zero' hU0
  have hG1 : d⁄dX ℚ G = G * d⁄dX ℚ U := by
    rw [hG, derivative_subst hs, derivative_exp]
  have hq := P250917.hU' S c U hSS hc hU
  have hGq : ((-8 : ℚ⟦X⟧) * X ^ 4 + (2 : ℚ⟦X⟧) * X ^ 3) * d⁄dX ℚ G = ((2 : ℚ⟦X⟧) * X ^ 2 * S + (-12 : ℚ⟦X⟧) * X ^ 2 + (-7 : ℚ⟦X⟧) * X * S + (11 : ℚ⟦X⟧) * X + (2 : ℚ⟦X⟧) * S + (-2 : ℚ⟦X⟧)) * G := by
    linear_combination ((2 : ℚ⟦X⟧) * X ^ 3 + (-8 : ℚ⟦X⟧) * X ^ 4) * hG1 + G * hq
  have e := congrArg (coeff n) (P250917.ode G S hGq (P250917.hS' S hSS) hSS)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  simp only [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega,
    show k + 5 - 3 = k + 2 by omega, show k + 5 - 4 = k + 1 by omega,
    show k + 5 - 5 = k by omega]
  norm_num only at e ⊢
  simp only [P250917.nC, sub_mul, add_mul, neg_mul, pow_succ, pow_zero, one_mul, mul_assoc, map_add,
    map_sub, map_neg, coeff_C_mul, P250917.cXd, coeff_succ_X_mul, coeff_derivative, coeff_X, coeff_one] at e
  simp at e
  unfold a
  rw [P250917.fs (k + 4) (k + 5) rfl, P250917.fs (k + 3) (k + 4) rfl, P250917.fs (k + 2) (k + 3) rfl,
    P250917.fs (k + 1) (k + 2) rfl, P250917.fs k (k + 1) rfl]
  push_cast at e ⊢
  linear_combination (k.factorial : ℚ) * e
