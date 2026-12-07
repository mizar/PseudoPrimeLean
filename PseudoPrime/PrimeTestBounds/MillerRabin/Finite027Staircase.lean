/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Complex.Exponential
import PseudoPrime.Analysis.ExponentialTaylorCertificates
import PseudoPrime.Analysis.GammaExpRationalBounds
import Mathlib.Algebra.BigOperators.Intervals

/-! # Samples and positive mass of the staircase for coefficient 0.27 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The signed interpolation knots of the staircase from the
global and tail coefficients manuscript, Appendix B. -/
private def staircaseKnots : Array ℤ :=
  #[367, -1022, 1647, 1222, 632, 177, -25, -659, -1500, -1649, -917, 1234, 2047, 1943, 1926, -404,
    -2160, -3322, -3271, -1529, 1433, 4839, 5821, 4384, 1604, -1206, -3749, -4953, -5593, -5708,
    9073, 30155, 34877, -10797, -3348, -23244, -11583, 20286, 39315, 45127, 37326, 25679, 19982,
    15488, 16003, 26850, 60775, 108664, 152070, 175756, 173832, 150177, 95032, 14663, -74076,
    -136062, -115271, 26800, 300228, 697474, 1187436, 1714799, 2201035, 2553251, 2680851, 2494705,
    1933216, 993881, -315666, -1959505, -3862218, -5913212, -7972052, -9867840, -11418886,
    -12433975, -12725660, -12115327, -10433966, -7534347, -3288035, 2409902, 9631149, 18411439,
    28772029, 40702752, 54169529, 69132698, 85516634, 103225339, 122141750, 142127851, 163031056,
    184687709, 206928080, 229583388, 252488782, 275493180, 298462701, 321281878, 343866561,
    366145293, 388065883, 409600480, 430729196, 451458607, 471805481, 491786278, 511421770,
    530730018, 549728312, 568431440, 586849853, 604988277, 622845868, 640416118, 657687704,
    674646627, 691276507, 707559688, 723478221, 739017821, 754167664, 768919449, 783267517,
    797204970, 810731150, 823841264, 836525072, 848778353, 860592996, 871961754, 882878304,
    893336443, 903330948, 912856529, 921909224, 930484926, 938578939, 946188077, 953304299,
    959923384, 966045525, 971666005, 976783408, 981395662, 985500527, 989096712, 992183154,
    994758947, 996823133, 998374593, 999411947, 999933412, 999936731, 999419149, 998377441,
    996808003, 994706972, 992070672, 988896099, 985181283, 980926070, 976132166, 970803971,
    964949174, 958578923, 951708351, 944356683, 936547234, 928307339, 919668089, 910663978,
    901332406, 891713096, 881847441, 871777774, 861546958, 851197739, 840772008, 830310310,
    819851304, 809431045, 799082153, 788833290, 778708648, 768727557, 758904419, 749248629,
    739764674, 730452235, 721306737, 712320395, 703483198, 694783850, 686210748, 677752693,
    669399898, 661144593, 652981206, 644906450, 636919222, 629020097, 621210658, 613492963,
    605869168, 598340736, 590907656, 583568894, 576322892, 569167791, 562101786, 555123207,
    548230539, 541422533, 534698175, 528056736, 521497592, 515020041, 508623053, 502305640,
    496066766, 489904991, 483819601, 477809027, 471873136, 466012043, 460223600, 454507017,
    448861406, 443285625, 437779059, 432340877, 426970249, 421666335, 416428307, 411255348,
    406146649, 401101411, 396118846, 391198173, 386338625, 381539444, 376799884, 372119205,
    367496673, 362931567, 358423167, 353970769, 349573675, 345231197, 340942656, 336707384,
    332524727, 328394035, 324314663, 320285973, 316307333, 312378115, 308497694, 304665448]

/-- Round a numerator with denominator 196608 to the nearest integer,
choosing the even integer when the distances are equal. -/
private def staircaseRound (n : ℤ) : ℤ :=
  let q := n / 196608
  let r := n % 196608
  if 2 * r < 196608 then q else if 196608 < 2 * r then q + 1 else q + q % 2

/-- Evaluate the four neighboring cubic interpolation knots at a grid index
before the exponential tail. The denominator is six times thirty-two cubed. -/
private def staircaseCubic (i : ℕ) : ℤ :=
  let k := min ((i + 31) / 32 - 2) 257
  let t : ℤ := (i : ℤ) - 32 * k
  let a := staircaseKnots[k]?.getD 0
  let b := staircaseKnots[k + 1]?.getD 0
  let c := staircaseKnots[k + 2]?.getD 0
  let d := staircaseKnots[k + 3]?.getD 0
  staircaseRound
    (1000000 *
      (-a * (t - 32) * (t - 64) * (t - 96) + 3 * b * t * (t - 64) * (t - 96) -
          3 * c * t * (t - 32) * (t - 96) +
        d * t * (t - 32) * (t - 64)))

/-- The rounded exponential tail starts at the final cubic knot.
Each step rounds the product by 5119/5121 to the nearest integer. -/
private def staircaseTail : ℕ → ℕ
  | 0 => 304665448000000
  | k + 1 => (5119 * staircaseTail k + 2560) / 5121

/-- The staircase heights on the grid of spacing 1/1280 are given
in units of 10^-15. The cubic interpolation ends at index 8320. -/
public def finite027StairSample (i : ℕ) : ℤ :=
  if i < 8320 then staircaseCubic i else staircaseTail (i - 8320)

private theorem staircase_tail_ratio : (5119 / 5121 : ℝ) ≤ Real.exp (-(1 / 2560 : ℝ)) := by
  have h :=
    Analysis.gamma_exp_taylor_lower_valid (t := (1 / 2560 : ℚ)) (n := 5) (by norm_num only)
      (by norm_num only)
  have hc : (5119 / 5121 : ℚ) ≤ Analysis.gammaExpTaylorLower (1 / 2560) 5 := by decide +kernel
  have hc' := (Rat.cast_le (K := ℝ)).mpr hc
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h hc'
  exact hc'.trans h

private theorem staircase_tail_step (k : ℕ) :
    (staircaseTail (k + 1) : ℝ) ≤ (5119 * (staircaseTail k : ℝ) + 2560) / 5121 := by
  have h := Nat.div_mul_le_self (5119 * staircaseTail k + 2560) 5121
  exact (le_div_iff₀ (by norm_num only)).mpr (by exact_mod_cast h)

private theorem staircase_tail_le (k : ℕ) :
    (staircaseTail k : ℝ) ≤ 304665448000000 * Real.exp (-(k : ℝ) / 2560) + 1281 := by
  induction k with
  | zero =>
    simp only [staircaseTail, Nat.cast_ofNat, Nat.cast_zero, neg_zero, zero_div, Real.exp_zero,
      mul_one]
    norm_num only
  | succ k ih =>
    have ht := staircase_tail_step k
    have h :=
      mul_le_mul_of_nonneg_right staircase_tail_ratio
        (mul_nonneg (by norm_num only : (0 : ℝ) ≤ 304665448000000)
          (Real.exp_pos (-(k : ℝ) / 2560)).le)
    rw [Nat.cast_succ, neg_add_rev, add_div, Real.exp_add]
    nlinarith only [ht, ih, h]

/-- Beyond index 8320 the original rounded tail is nonnegative and
bounded above by the endpoint exponential and a uniform rounding allowance. -/
public theorem finite027_stair_tail_bound {i : ℕ} (hi : 8320 ≤ i) :
    0 ≤ finite027StairSample i ∧
      (finite027StairSample i : ℝ) ≤
        304665448000000 * Real.exp (-((i - 8320 : ℕ) : ℝ) / 2560) + 1281 := by
  rw [finite027StairSample, ite_eq_right (not_lt_of_ge hi)]
  exact ⟨Int.natCast_nonneg _, by simpa only [Int.cast_natCast] using staircase_tail_le (i - 8320)⟩

/-- An upper bound, rounded up in units of 10^-12, for exp(-k/160).
Coarse blocks of sixteen samples share this weight. -/
private def staircaseNextDecay (ticks : ℕ) : ℕ :=
  (993770 * ticks + 999999) / 1000000

private def staircaseDecay : ℕ → ℕ
  | 0 => 1000000000000
  | k + 1 => staircaseNextDecay (staircaseDecay k)

private theorem staircase_decay_step (k : ℕ) :
    (0.993770 : ℝ) * staircaseDecay k ≤ staircaseDecay (k + 1) := by
  let a := 993770 * staircaseDecay k + 999999
  have h :
    (1000000 : ℝ) * (staircaseDecay (k + 1) : ℝ) + (a % 1000000 : ℕ) =
      993770 * (staircaseDecay k : ℝ) + 999999 := by
    rw [staircaseDecay, staircaseNextDecay]
    exact_mod_cast Nat.div_add_mod a 1000000
  have hm : ((a % 1000000 : ℕ) : ℝ) ≤ 999999 := by
    exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt a (by decide : 0 < 1000000))
  linarith only [h, hm]

private theorem staircase_decay_ratio : Real.exp (-(1 / 160 : ℝ)) ≤ 0.993770 := by
  have hu := Analysis.gamma_exp_taylor_upper_valid (t := (1 / 160 : ℚ)) (by norm_num only)
  have hq : Analysis.gammaExpTaylorUpper (1 / 160) ≤ (993770 / 1000000 : ℚ) := by decide +kernel
  have h := hu.trans ((Rat.cast_le (K := ℝ)).mpr hq)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
  exact h

private theorem staircase_decay_ge (k : ℕ) :
    Real.exp (-(k : ℝ) / 160) ≤ (staircaseDecay k : ℝ) / 1000000000000 := by
  induction k with
  | zero =>
    simp only [staircaseDecay, Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, Nat.cast_ofNat]
    norm_num only
  | succ k
    ih =>
    have hmul :=
      mul_le_mul staircase_decay_ratio ih (Real.exp_pos _).le
        (by norm_num only : (0 : ℝ) ≤ 0.993770)
    rw [Nat.cast_succ, neg_add_rev, add_div, Real.exp_add]
    linarith only [hmul, staircase_decay_step k]

private def staircasePrefixCap (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => max (staircasePrefixCap a n) (staircaseCubic (a + n)).toNat

/-- A block maximum of the positive cubic heights. Only the first 420
blocks enter the large-lag correlation bounds. -/
private def staircasePositiveCap (j : ℕ) : ℕ :=
  staircasePrefixCap (16 * j) 16

private def staircaseMassTicks (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, staircasePositiveCap j * staircaseDecay j

private def staircaseSliceTicks (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 20, staircasePositiveCap (20 * j + i) * staircaseDecay (20 * j + i)

private def staircaseScan (a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (staircaseDecay a, 0)
  | n + 1 =>
    let subtotal := staircaseScan a n
    (staircaseNextDecay subtotal.1, subtotal.2 + staircasePositiveCap (a + n) * subtotal.1)

private theorem staircase_scan_eq (a n : ℕ) :
    staircaseScan a n =
      (staircaseDecay (a + n),
        ∑ i ∈ Finset.range n, staircasePositiveCap (a + i) * staircaseDecay (a + i)) := by
  induction n with
  | zero => simp only [staircaseScan, Nat.add_zero, Finset.sum_range_zero]
  | succ n ih =>
    rw [staircaseScan, ih, Finset.sum_range_succ]
    rfl

private theorem staircase_slice_scan (j : ℕ) :
    staircaseSliceTicks j = (staircaseScan (20 * j) 20).2 := by
  rw [staircase_scan_eq]
  rfl

private theorem staircase_mass_slice_eq (m : ℕ) :
    staircaseMassTicks (20 * m) = ∑ j ∈ Finset.range m, staircaseSliceTicks j := by
  induction m with
  | zero => simp only [staircaseMassTicks, Nat.mul_zero, Finset.sum_range_zero]
  | succ m ih =>
    rw [staircaseMassTicks] at ih
    rw [Nat.mul_succ, staircaseMassTicks, Finset.sum_range_add,
      Finset.sum_range_succ staircaseSliceTicks m, ih, staircaseSliceTicks]

private theorem staircase_prefix_cap_ge {a i n : ℕ} (hi : i < n) :
    (staircaseCubic (a + i)).toNat ≤ staircasePrefixCap a n := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    rw [staircasePrefixCap]
    rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with h | h
    · exact (ih h).trans (le_max_left _ _)
    · rw [h]
      exact le_max_right _ _

private noncomputable def staircaseWeighted (i : ℕ) : ℝ :=
  ((staircaseCubic i).toNat : ℝ) * Real.exp (-(i : ℝ) / 2560)

private theorem staircase_weighted_block (j : ℕ) :
    (∑ i ∈ Finset.range 16, staircaseWeighted (16 * j + i)) ≤
      16 * (staircasePositiveCap j : ℝ) * staircaseDecay j / 1000000000000 := by
  calc
    _ ≤
        ∑ _i ∈ Finset.range 16,
          (staircasePositiveCap j : ℝ) * ((staircaseDecay j : ℝ) / 1000000000000) :=
      by
      apply Finset.sum_le_sum
      intro i hi
      have hcap : ((staircaseCubic (16 * j + i)).toNat : ℝ) ≤ staircasePositiveCap j :=
        Nat.cast_le.mpr (staircase_prefix_cap_ge (Finset.mem_range.mp hi))
      have harg : -((16 * j + i : ℕ) : ℝ) / 2560 ≤ -(j : ℝ) / 160 := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        linarith only [Nat.cast_nonneg (α := ℝ) i]
      exact
        mul_le_mul hcap ((Real.exp_le_exp.mpr harg).trans (staircase_decay_ge j))
          (Real.exp_pos _).le (Nat.cast_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
      ring

private theorem staircase_weighted_prefix (m : ℕ) :
    (∑ i ∈ Finset.range (16 * m), staircaseWeighted i) ≤
      16 * (staircaseMassTicks m : ℝ) / 1000000000000 := by
  induction m with
  | zero =>
    simp only [staircaseMassTicks, Finset.sum_range_zero, Nat.cast_zero, mul_zero, zero_div,
      le_refl]
  | succ m
    ih =>
    rw [Nat.mul_succ, Finset.sum_range_add staircaseWeighted (16 * m) 16, staircaseMassTicks,
      Finset.sum_range_succ (fun j ↦ staircasePositiveCap j * staircaseDecay j) m]
    rw [staircaseMassTicks] at ih
    simp only [Nat.cast_add, Nat.cast_mul]
    linarith only [ih, staircase_weighted_block m]

private def staircaseSliceCap (j : ℕ) : ℕ :=
  (#[8610000000000000000000, 14830000000000000000000, 36120000000000000000000,
          281300000000000000000000, 834430000000000000000000, 2187300000000000000000000,
          14666640000000000000000000, 0, 336414670000000000000000000, 1427980260000000000000000000,
          2443914340000000000000000000, 3057619380000000000000000000, 3354523350000000000000000000,
          3387117580000000000000000000, 3211489730000000000000000000, 2885816100000000000000000000,
          2463265760000000000000000000, 1992545520000000000000000000, 1556361740000000000000000000,
          1210154150000000000000000000, 942886660000000000000000000])[j]?.getD
    0

private theorem staircase_slice_check_0 : staircaseSliceTicks 0 ≤ staircaseSliceCap 0 := by
  rw [staircase_slice_scan]
  decide +kernel

private theorem staircase_slice_check_1 : staircaseSliceTicks 1 ≤ staircaseSliceCap 1 := by
  rw [staircase_slice_scan]
  decide +kernel

private theorem staircase_slice_check_2 : staircaseSliceTicks 2 ≤ staircaseSliceCap 2 := by
  rw [staircase_slice_scan]
  decide +kernel

private theorem staircase_slice_check_3 : staircaseSliceTicks 3 ≤ staircaseSliceCap 3 := by
  rw [staircase_slice_scan]
  decide +kernel

private theorem staircase_slice_check_4 : staircaseSliceTicks 4 ≤ staircaseSliceCap 4 := by
  rw [staircase_slice_scan]
  decide +kernel

private theorem staircase_slice_check_5 : staircaseSliceTicks 5 ≤ staircaseSliceCap 5 := by
  rw [staircase_slice_scan]
  decide +kernel

private theorem staircase_slice_check_6 : staircaseSliceTicks 6 ≤ staircaseSliceCap 6 := by
  rw [staircase_slice_scan]
  decide +kernel

private theorem staircase_slice_check_7 : staircaseSliceTicks 7 ≤ staircaseSliceCap 7 := by
  rw [staircase_slice_scan]
  decide +kernel

private theorem staircase_slice_check_8 : staircaseSliceTicks 8 ≤ staircaseSliceCap 8 := by
  rw [staircase_slice_scan]
  decide +kernel

private theorem staircase_slice_check_9 : staircaseSliceTicks 9 ≤ staircaseSliceCap 9 := by
  rw [staircase_slice_scan]
  decide +kernel

private theorem staircase_slice_check_10 : staircaseSliceTicks 10 ≤ staircaseSliceCap 10 := by
  rw [staircase_slice_scan]
  decide +kernel

private theorem staircase_slice_check_11 : staircaseSliceTicks 11 ≤ staircaseSliceCap 11 := by
  rw [staircase_slice_scan]
  decide +kernel

private theorem staircase_slice_check_12 : staircaseSliceTicks 12 ≤ staircaseSliceCap 12 := by
  rw [staircase_slice_scan]
  decide +kernel

private theorem staircase_slice_check_13 : staircaseSliceTicks 13 ≤ staircaseSliceCap 13 := by
  rw [staircase_slice_scan]
  decide +kernel

private theorem staircase_slice_check_14 : staircaseSliceTicks 14 ≤ staircaseSliceCap 14 := by
  rw [staircase_slice_scan]
  decide +kernel

private theorem staircase_slice_check_15 : staircaseSliceTicks 15 ≤ staircaseSliceCap 15 := by
  rw [staircase_slice_scan]
  decide +kernel

private theorem staircase_slice_check_16 : staircaseSliceTicks 16 ≤ staircaseSliceCap 16 := by
  rw [staircase_slice_scan]
  decide +kernel

private theorem staircase_slice_check_17 : staircaseSliceTicks 17 ≤ staircaseSliceCap 17 := by
  rw [staircase_slice_scan]
  decide +kernel

private theorem staircase_slice_check_18 : staircaseSliceTicks 18 ≤ staircaseSliceCap 18 := by
  rw [staircase_slice_scan]
  decide +kernel

private theorem staircase_slice_check_19 : staircaseSliceTicks 19 ≤ staircaseSliceCap 19 := by
  rw [staircase_slice_scan]
  decide +kernel

private theorem staircase_slice_check_20 : staircaseSliceTicks 20 ≤ staircaseSliceCap 20 := by
  rw [staircase_slice_scan]
  decide +kernel

private theorem staircase_slice_le (j : Fin 21) :
    staircaseSliceTicks j.val ≤ staircaseSliceCap j.val := by
  fin_cases j
  · exact staircase_slice_check_0
  · exact staircase_slice_check_1
  · exact staircase_slice_check_2
  · exact staircase_slice_check_3
  · exact staircase_slice_check_4
  · exact staircase_slice_check_5
  · exact staircase_slice_check_6
  · exact staircase_slice_check_7
  · exact staircase_slice_check_8
  · exact staircase_slice_check_9
  · exact staircase_slice_check_10
  · exact staircase_slice_check_11
  · exact staircase_slice_check_12
  · exact staircase_slice_check_13
  · exact staircase_slice_check_14
  · exact staircase_slice_check_15
  · exact staircase_slice_check_16
  · exact staircase_slice_check_17
  · exact staircase_slice_check_18
  · exact staircase_slice_check_19
  · exact staircase_slice_check_20

private theorem staircase_mass_le {m : ℕ} (hm : m ≤ 21) :
    staircaseMassTicks (20 * m) ≤ ∑ j ∈ Finset.range m, staircaseSliceCap j := by
  rw [staircase_mass_slice_eq]
  exact Finset.sum_le_sum fun j hj ↦ staircase_slice_le ⟨j, (Finset.mem_range.mp hj).trans_le hm⟩

/-- The positive weighted prefix of the cubic part of the staircase, in
the original height and grid units. This is used to bound correlations
whose second factor lies on the exponential tail. -/
public noncomputable def finite027StairPosMass (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, staircaseWeighted i) / 1280000000000000000

private theorem staircase_pos_mass_from_ticks {m M : ℕ} (hm : m ≤ 21)
    (hcheck : (∑ j ∈ Finset.range m, staircaseSliceCap j) ≤ M) :
    finite027StairPosMass (320 * m) ≤ (M : ℝ) / 80000000000000000000000000000 := by
  have h := staircase_weighted_prefix (20 * m)
  rw [← Nat.mul_assoc] at h
  have hmass : (staircaseMassTicks (20 * m) : ℝ) ≤ M :=
    Nat.cast_le.mpr ((staircase_mass_le hm).trans hcheck)
  unfold finite027StairPosMass
  apply (div_le_iff₀ (by norm_num only)).mpr
  linarith only [h, hmass]

/-- The four positive prefix masses required for lags starting at
23, 24, 25 and 26. The certificate groups the first 6720 samples into
420 blocks with independent finite checks. -/
public theorem finite027_stair_positive_masses :
    finite027StairPosMass 6720 ≤ 0.354 ∧
      finite027StairPosMass 5440 ≤ 0.283 ∧
      finite027StairPosMass 4160 ≤ 0.133 ∧ finite027StairPosMass 2880 ≤ 0.0045 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h :=
      staircase_pos_mass_from_ticks (m := 21) (M := 28320000000000000000000000000) (by decide)
        (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      staircase_pos_mass_from_ticks (m := 17) (M := 22640000000000000000000000000) (by decide)
        (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      staircase_pos_mass_from_ticks (m := 13) (M := 10640000000000000000000000000) (by decide)
        (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      staircase_pos_mass_from_ticks (m := 9) (M := 360000000000000000000000000) (by decide)
        (by decide +kernel)
    norm_num only [Nat.cast_ofNat] at h ⊢
    exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
