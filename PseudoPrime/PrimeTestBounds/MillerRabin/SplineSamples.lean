/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith

/-! # Integer samples of the fixed Miller–Rabin spline staircase -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The compact control data of Appendix B, spaced by 32 staircase cells.
The rational cubic interpolant is evaluated before rounding to the integer grid. -/
private def controlKnots : Array ℤ :=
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

/-- Round an exact rational to the nearest integer, taking the even integer
at a tie. This is the rule used for the interpolated control data. -/
private def roundEven (x : ℚ) : ℤ :=
  let a := ⌊x⌋
  let t := x - a
  if t < 1 / 2 then a else if 1 / 2 < t then a + 1 else a + a % 2

/-- Evaluate the four-point cubic in the control-knot region and scale its
rounded value to an integer numerator with denominator `10^15`. -/
private def cubicSampleRat (i : ℕ) : ℤ :=
  let k := min ((i + 31) / 32 - 2) (controlKnots.size - 4)
  let t : ℤ := (i : ℤ) - 32 * (k : ℤ)
  let z : ℚ := (t : ℚ) / 32
  let a := (controlKnots[k]?.getD 0 : ℚ)
  let b := (controlKnots[k + 1]?.getD 0 : ℚ)
  let c := (controlKnots[k + 2]?.getD 0 : ℚ)
  let d := (controlKnots[k + 3]?.getD 0 : ℚ)
  roundEven
    (10 ^ 6 *
      (-a * (z - 1) * (z - 2) * (z - 3) / 6 + b * z * (z - 2) * (z - 3) / 2 -
          c * z * (z - 1) * (z - 3) / 2 +
        d * z * (z - 1) * (z - 2) / 6))

/-- Round a numerator over the common cubic denominator using Euclidean
division. Comparing its remainder to half the denominator avoids rational gcds. -/
private def roundCubicNumerator (n : ℤ) : ℤ :=
  let a := n / 196608
  let r := n % 196608
  if r < 98304 then a else if 98304 < r then a + 1 else a + a % 2

/-- Integer rounding over the fixed denominator agrees with rational
ties-to-even rounding, including negative numerators. -/
private theorem round_cubic_num_eq (n : ℤ) :
    roundCubicNumerator n = roundEven ((n : ℚ) / 196608) := by
  have hfloor : ⌊(n : ℚ) / 196608⌋ = n / 196608 := Rat.floor_intCast_div_natCast n 196608
  have hmod : ((n % 196608 : ℤ) : ℚ) = (n : ℚ) - 196608 * ((n / 196608 : ℤ) : ℚ) := by
    exact_mod_cast Int.emod_def n 196608
  have hf : (n : ℚ) / 196608 - ((n / 196608 : ℤ) : ℚ) = ((n % 196608 : ℤ) : ℚ) / 196608 := by
    rw [hmod]
    ring
  have hleft : (((n % 196608 : ℤ) : ℚ) / 196608 < 1 / 2) ↔ n % 196608 < 98304 := by
    rw [div_lt_iff₀ (by decide : (0 : ℚ) < 196608)]
    norm_num only
    exact Int.cast_lt
  have hright : (1 / 2 < ((n % 196608 : ℤ) : ℚ) / 196608) ↔ 98304 < n % 196608 := by
    rw [lt_div_iff₀ (by decide : (0 : ℚ) < 196608)]
    norm_num only
    exact Int.cast_lt
  dsimp only [roundCubicNumerator, roundEven]
  simp only [hfloor, hf, hleft, hright]

/-- Evaluate the cubic on the integer grid with a single common denominator
`6 * 32^3`. This is the executable version of the rational interpolant. -/
private def cubicSample (i : ℕ) : ℤ :=
  let k := min ((i + 31) / 32 - 2) (controlKnots.size - 4)
  let t : ℤ := (i : ℤ) - 32 * (k : ℤ)
  let a := controlKnots[k]?.getD 0
  let b := controlKnots[k + 1]?.getD 0
  let c := controlKnots[k + 2]?.getD 0
  let d := controlKnots[k + 3]?.getD 0
  roundCubicNumerator
    (10 ^ 6 *
      (-a * (t - 32) * (t - 64) * (t - 96) + 3 * b * t * (t - 64) * (t - 96) -
          3 * c * t * (t - 32) * (t - 96) +
        d * t * (t - 32) * (t - 64)))

/-- Clearing the common denominator in the four Lagrange basis polynomials
preserves the rounded staircase numerator. -/
private theorem cubic_num_eval (a b c d t : ℤ) :
    let z : ℚ := (t : ℚ) / 32
    roundCubicNumerator
        (10 ^ 6 *
          (-a * (t - 32) * (t - 64) * (t - 96) + 3 * b * t * (t - 64) * (t - 96) -
              3 * c * t * (t - 32) * (t - 96) +
            d * t * (t - 32) * (t - 64))) =
      roundEven
        (10 ^ 6 *
          (-(a : ℚ) * (z - 1) * (z - 2) * (z - 3) / 6 + (b : ℚ) * z * (z - 2) * (z - 3) / 2 -
              (c : ℚ) * z * (z - 1) * (z - 3) / 2 +
            (d : ℚ) * z * (z - 1) * (z - 2) / 6)) := by
  dsimp only
  rw [round_cubic_num_eq]
  congr 1
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat]
  ring

/-- Instantiate the integer-to-rational identity with the four selected knots. -/
private theorem cubic_sample_eq_rat (i : ℕ) : cubicSample i = cubicSampleRat i := by
  let k := min ((i + 31) / 32 - 2) (controlKnots.size - 4)
  exact
    cubic_num_eval (controlKnots[k]?.getD 0) (controlKnots[k + 1]?.getD 0)
      (controlKnots[k + 2]?.getD 0) (controlKnots[k + 3]?.getD 0) ((i : ℤ) - 32 * (k : ℤ))

/-- One rounded decay step after the last control knot. The floor is
Euclidean division by the positive integer `5121`. -/
private def decaySample (a : ℤ) : ℤ :=
  (5119 * a + 2560) / 5121

/-- At index `i < 36160`, return the staircase height numerator on
`[-13/4 + i/1280, -13/4 + (i+1)/1280)` with denominator `10^15`.
The heights vanish beyond the final cell. -/
def splineSample (i : ℕ) : ℤ :=
  if i < 36160 then if i ≤ 8320 then cubicSample i else (decaySample^[i - 8320]) (cubicSample 8320)
  else 0

/-- In the control region the integer evaluator has exactly the value of
the rational Appendix B interpolant, with the same rounding convention. -/
private theorem spline_sample_control {i : ℕ} (hi : i ≤ 8320) :
    splineSample i = cubicSampleRat i := by
  rw [splineSample, ite_eq_left (hi.trans_lt (by decide)), ite_eq_left hi, cubic_sample_eq_rat]

/-- The sample at the first cell is the first control value with its fixed scale. -/
theorem spline_sample_zero : splineSample 0 = 367000000 := by decide +kernel

/-- The first interpolated cell uses the cubic rather than the decay step. -/
theorem spline_sample_one : splineSample 1 = 191124756 := by decide +kernel

/-- The sample at the last control point still uses the cubic. -/
theorem spline_sample_last_knot : splineSample 8320 = 304665448000000 := by decide +kernel

/-- The first cell after the last knot uses the rounded decay recurrence. -/
theorem spline_sample_first_decay : splineSample 8321 = 304546461298965 := by decide +kernel

/-- Within the decay region, consecutive height numerators obey the
integer recurrence. This also covers the first step from the last knot. -/
theorem spline_sample_decay {i : ℕ} (hi : 8320 ≤ i) (hj : i + 1 < 36160) :
    splineSample (i + 1) = (5119 * splineSample i + 2560) / 5121 := by
  have hnext : ¬i + 1 ≤ 8320 := fun h ↦ (Nat.lt_succ_self i).not_ge (h.trans hi)
  rw [splineSample, ite_eq_left hj, ite_eq_right hnext]
  have hidec : splineSample i = (decaySample^[i - 8320]) (cubicSample 8320) := by
    rcases lt_or_eq_of_le hi with h | rfl
    · rw [splineSample, ite_eq_left ((Nat.lt_succ_self i).trans hj), ite_eq_right h.not_ge]
    · rw [splineSample, ite_eq_left (by decide : 8320 < 36160), ite_eq_left le_rfl, Nat.sub_self,
        Function.iterate_zero_apply]
  rw [Nat.sub_add_comm hi, Function.iterate_succ_apply', hidec, decaySample]

/-- The finite integer convolution of the staircase numerators. The
coefficient at `k` pairs cell `i` with cell `k-i` whenever both are in range. -/
@[expose]
def splineConvCoeff (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc (k - 36159) (min k 36159), splineSample i * splineSample (k - i)

/-- The first convolution coefficient is the square of the first sample. -/
theorem spline_conv_zero : splineConvCoeff 0 = 367000000 ^ 2 := by
  rw [splineConvCoeff, Nat.zero_sub, min_eq_left (Nat.zero_le _), Finset.Icc_self,
    Finset.sum_singleton, Nat.sub_zero, spline_sample_zero, sq]

/-- The unit-width overlap of two translated grid cells is a triangular hat.
This form extends the overlap by zero off the two-cell support. -/
@[expose]
def splineGridHat (x : ℝ) : ℝ :=
  max 0 (1 - |x|)

/-- The length of the intersection of a unit cell at `a` and a reflected
unit cell with right endpoint `u-b` is the hat centered at `a+b+1`. -/
theorem spline_grid_overlap (a b u : ℝ) :
    max 0 (min (a + 1) (u - b) - max a (u - b - 1)) = splineGridHat (u - a - b - 1) := by
  rcases le_total (u - b) (a + 1) with h | h
  · have h₁ : u - b - 1 ≤ a := by linarith only [h]
    have h₂ : u - a - b - 1 ≤ 0 := by linarith only [h]
    rw [min_eq_right h, max_eq_left h₁, splineGridHat, abs_of_nonpos h₂]
    congr 1
    ring
  · have h₁ : a ≤ u - b - 1 := by linarith only [h]
    have h₂ : 0 ≤ u - a - b - 1 := by linarith only [h]
    rw [min_eq_left h, max_eq_right h₁, splineGridHat, abs_of_nonneg h₂]
    congr 1
    ring

/-- Within a cell of the normalized grid, only the hats at the two endpoints
contribute. The finite sum is exactly linear interpolation of those values. -/
theorem spline_grid_interpolate (s : Finset ℕ) (c : ℕ → ℝ) {k : ℕ} {t : ℝ} (hk : k ∈ s)
    (hk' : k + 1 ∈ s) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (∑ j ∈ s, c j * splineGridHat ((k : ℝ) + t - j)) = (1 - t) * c k + t * c (k + 1) := by
  have hsub : {k, k + 1} ⊆ s :=
    Finset.insert_subset_iff.mpr ⟨hk, Finset.singleton_subset_iff.mpr hk'⟩
  have hz : ∀ j ∈ s, j ∉ ({k, k + 1} : Finset ℕ) → c j * splineGridHat ((k : ℝ) + t - j) = 0 := by
    intro j _ hj
    have hne : j ≠ k := fun h ↦ hj (h ▸ Finset.mem_insert_self _ _)
    have hne' : j ≠ k + 1 := fun h ↦ hj (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have habs : 1 ≤ |(k : ℝ) + t - j| := by
      rcases lt_or_gt_of_ne hne with h | h
      · have hc : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
        exact (by linarith only [hc, ht₀] : 1 ≤ (k : ℝ) + t - j).trans (le_abs_self _)
      · have hj' : k + 1 < j := lt_of_le_of_ne (Nat.succ_le_of_lt h) hne'.symm
        have hc : (k : ℝ) + 2 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hj')
        exact (by linarith only [hc, ht₁] : 1 ≤ -((k : ℝ) + t - j)).trans (neg_le_abs _)
    rw [splineGridHat, max_eq_left (sub_nonpos.mpr habs), mul_zero]
  rw [← Finset.sum_subset hsub hz,
    Finset.sum_insert
      (by exact fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self k) (Finset.mem_singleton.mp h)),
    Finset.sum_singleton, splineGridHat, splineGridHat]
  rw [show (k : ℝ) + t - (k : ℝ) = t by ring, Nat.cast_add, Nat.cast_one,
    show (k : ℝ) + t - ((k : ℝ) + 1) = t - 1 by ring, abs_of_nonneg ht₀,
    abs_of_nonpos (sub_nonpos.mpr ht₁), max_eq_right (sub_nonneg.mpr ht₁)]
  rw [show 1 - -(t - 1) = t by ring, max_eq_right ht₀, mul_comm (c k), mul_comm (c (k + 1))]

/-- The real spline value at grid node `-13/2 + k/1280`. Interior values
use the corresponding integer convolution coefficient and the scale
introduced by the cell width and the two staircase heights. -/
@[expose]
noncomputable def splineGridValue (k : ℕ) : ℝ :=
  if k = 0 then 0 else (splineConvCoeff (k - 1) : ℝ) / (1280 * (10 ^ 15 : ℝ) ^ 2)

/-- The continuous grid model of the fixed convolution on the real line.
Its hats have width two cells, and the first support endpoint is `-13/2`. -/
@[expose]
noncomputable def fixedSpline (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 72321, splineGridValue k * splineGridHat (1280 * (u + 13 / 2) - k)

/-- On every cell of the fixed grid, the real spline is the interpolation
of its two exact rational knot values. -/
theorem fixed_spline_interpolate {k : ℕ} (hk : k < 72320) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    fixedSpline (((k : ℝ) + t) / 1280 - 13 / 2) =
      (1 - t) * splineGridValue k + t * splineGridValue (k + 1) := by
  rw [fixedSpline, show 1280 * (((k : ℝ) + t) / 1280 - 13 / 2 + 13 / 2) = (k : ℝ) + t by ring]
  exact
    spline_grid_interpolate _ _ (Finset.mem_range.mpr (hk.trans (by decide)))
      (Finset.mem_range.mpr (Nat.succ_lt_succ hk)) ht₀ ht₁

/-- The signed envelope of the fixed spline. At negative arguments it
interpolates the worst trace multiples of the knot values. The origin
and the positive half-line instead use the original spline. -/
@[expose]
noncomputable def fixedSplineEnvelope (u : ℝ) : ℝ :=
  if 0 ≤ u then fixedSpline u
  else
    ∑ k ∈ Finset.range 72321,
      min (splineGridValue k) (-splineGridValue k / 3) * splineGridHat (1280 * (u + 13 / 2) - k)

/-- On and above the cutoff, the fixed envelope uses the right-hand spline value. -/
theorem fixed_spline_envelope_nonneg {u : ℝ} (hu : 0 ≤ u) :
    fixedSplineEnvelope u = fixedSpline u := by rw [fixedSplineEnvelope, ite_eq_left hu]

/-- If the normalized argument is negative, the hats can contribute only
at the first node. A zero first coefficient therefore gives a zero sum. -/
private theorem spline_sum_before_grid (c : ℕ → ℝ) (hc : c 0 = 0) {x : ℝ} (hx : x < 0) :
    (∑ k ∈ Finset.range 72321, c k * splineGridHat (x - k)) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k = 0
  · rw [hk, hc, zero_mul]
  · have h₁ : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hk)
    have hg : 1 ≤ |x - (k : ℝ)| :=
      (by linarith only [hx, h₁] : 1 ≤ -(x - (k : ℝ))).trans (neg_le_abs _)
    rw [splineGridHat, max_eq_left (sub_nonpos.mpr hg), mul_zero]

/-- Below the cutoff, every fixed spline value and its signed envelope
admit the same interpolation parameter. The left exterior is covered by
the zero coefficients, so the envelope hypothesis needs no support exception. -/
theorem fixed_spline_envelope_cell {u : ℝ} (hu : u < 0) :
    ∃ A B t : ℝ,
      0 ≤ t ∧
        t ≤ 1 ∧
        fixedSpline u = (1 - t) * A + t * B ∧
        fixedSplineEnvelope u ≤ (1 - t) * min A (-A / 3) + t * min B (-B / 3) := by
  let x := 1280 * (u + 13 / 2)
  by_cases hx : 0 ≤ x
  · let k := ⌊x⌋₊
    let t := x - (k : ℝ)
    have hk : k < 72320 :=
      (Nat.floor_lt hx).2
        (by
          change 1280 * (u + 13 / 2) < (72320 : ℝ)
          linarith only [hu])
    have ht₀ : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hx)
    have ht₁ : t ≤ 1 := by
      have hh := Nat.lt_floor_add_one x
      change x < (k : ℝ) + 1 at hh
      change x - (k : ℝ) ≤ 1
      linarith only [hh]
    have hxt : x = (k : ℝ) + t := by
      dsimp only [t]; ring
    have ha : k ∈ Finset.range 72321 := Finset.mem_range.mpr (hk.trans (by decide))
    have hb : k + 1 ∈ Finset.range 72321 := Finset.mem_range.mpr (Nat.succ_lt_succ hk)
    refine ⟨splineGridValue k, splineGridValue (k + 1), t, ht₀, ht₁, ?_, ?_⟩
    · rw [fixedSpline, show 1280 * (u + 13 / 2) = x from rfl, hxt]
      exact spline_grid_interpolate _ _ ha hb ht₀ ht₁
    · rw [fixedSplineEnvelope, ite_eq_right hu.not_ge, show 1280 * (u + 13 / 2) = x from rfl, hxt,
        spline_grid_interpolate _ _ ha hb ht₀ ht₁]
  · have hz : splineGridValue 0 = 0 := by rw [splineGridValue, ite_eq_left rfl]
    have hf : fixedSpline u = 0 := spline_sum_before_grid splineGridValue hz (lt_of_not_ge hx)
    have he : fixedSplineEnvelope u = 0 := by
      rw [fixedSplineEnvelope, ite_eq_right hu.not_ge]
      apply spline_sum_before_grid _ _ (lt_of_not_ge hx)
      rw [hz, neg_zero, zero_div, min_self]
    refine ⟨0, 0, 0, le_rfl, zero_le_one, ?_, ?_⟩
    · rw [hf, mul_zero, mul_zero, zero_add]
    · rw [he, neg_zero, zero_div, min_self, mul_zero, mul_zero, zero_add]

/-- A bounded block of squared staircase samples. Proving each block separately
keeps the exact integer evaluation independent of the length of the full grid. -/
private def splineSquareBlock (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range 256, splineSample (256 * k + j) ^ 2

/-- Exact square sum of staircase block 0. -/
private theorem spline_square_block_0 : splineSquareBlock 0 = 217498101834575280725 := by
  decide +kernel

/-- Exact square sum of staircase block 1. -/
private theorem spline_square_block_1 : splineSquareBlock 1 = 624646589696395207316 := by
  decide +kernel

/-- Exact square sum of staircase block 2. -/
private theorem spline_square_block_2 : splineSquareBlock 2 = 3423297490668025897700 := by
  decide +kernel

/-- Exact square sum of staircase block 3. -/
private theorem spline_square_block_3 : splineSquareBlock 3 = 57130371303454643114230 := by
  decide +kernel

/-- Exact square sum of staircase block 4. -/
private theorem spline_square_block_4 : splineSquareBlock 4 = 183964133746363392318877 := by
  decide +kernel

/-- Exact square sum of staircase block 5. -/
private theorem spline_square_block_5 : splineSquareBlock 5 = 919155657362379523414424 := by
  decide +kernel

/-- Exact square sum of staircase block 6. -/
private theorem spline_square_block_6 : splineSquareBlock 6 = 4400902992782051983082220 := by
  decide +kernel

/-- Exact square sum of staircase block 7. -/
private theorem spline_square_block_7 : splineSquareBlock 7 = 633145100456820674655499492 := by
  decide +kernel

/-- Exact square sum of staircase block 8. -/
private theorem spline_square_block_8 : splineSquareBlock 8 = 3090838994155467543451429596 := by
  decide +kernel

/-- Exact square sum of staircase block 9. -/
private theorem spline_square_block_9 : splineSquareBlock 9 = 28804828570366245178177510774 := by
  decide +kernel

/-- Exact square sum of staircase block 10. -/
private theorem spline_square_block_10 : splineSquareBlock 10 = 446022763494633241093205924410 := by
  decide +kernel

/-- Exact square sum of staircase block 11. -/
private theorem spline_square_block_11 :
    splineSquareBlock 11 = 7549362443657577005950330720107 := by decide +kernel

/-- Exact square sum of staircase block 12. -/
private theorem spline_square_block_12 :
    splineSquareBlock 12 = 30754327768550452674772814783125 := by decide +kernel

/-- Exact square sum of staircase block 13. -/
private theorem spline_square_block_13 :
    splineSquareBlock 13 = 67168131536479764040600734919492 := by decide +kernel

/-- Exact square sum of staircase block 14. -/
private theorem spline_square_block_14 :
    splineSquareBlock 14 = 110761163444501945924168959376566 := by decide +kernel

/-- Exact square sum of staircase block 15. -/
private theorem spline_square_block_15 :
    splineSquareBlock 15 = 156806288635462182757046742880775 := by decide +kernel

/-- Exact square sum of staircase block 16. -/
private theorem spline_square_block_16 :
    splineSquareBlock 16 = 199074667274441544612050073912902 := by decide +kernel

/-- Exact square sum of staircase block 17. -/
private theorem spline_square_block_17 :
    splineSquareBlock 17 = 232018250548404666775758718128231 := by decide +kernel

/-- Exact square sum of staircase block 18. -/
private theorem spline_square_block_18 :
    splineSquareBlock 18 = 251311034646016740319066979801373 := by decide +kernel

/-- Exact square sum of staircase block 19. -/
private theorem spline_square_block_19 :
    splineSquareBlock 19 = 254464073240172667163872250514569 := by decide +kernel

/-- Exact square sum of staircase block 20. -/
private theorem spline_square_block_20 :
    splineSquareBlock 20 = 240661581185590429511160806009643 := by decide +kernel

/-- Exact square sum of staircase block 21. -/
private theorem spline_square_block_21 :
    splineSquareBlock 21 = 212077589171643931706651194320998 := by decide +kernel

/-- Exact square sum of staircase block 22. -/
private theorem spline_square_block_22 :
    splineSquareBlock 22 = 176707983507543448909946306211034 := by decide +kernel

/-- Exact square sum of staircase block 23. -/
private theorem spline_square_block_23 :
    splineSquareBlock 23 = 144066466859199159323490419139984 := by decide +kernel

/-- Exact square sum of staircase block 24. -/
private theorem spline_square_block_24 :
    splineSquareBlock 24 = 117834474810571063257003554701206 := by decide +kernel

/-- Exact square sum of staircase block 25. -/
private theorem spline_square_block_25 :
    splineSquareBlock 25 = 96547894091679015194553013799031 := by decide +kernel

/-- Exact square sum of staircase block 26. -/
private theorem spline_square_block_26 :
    splineSquareBlock 26 = 79051254322430337191635688907625 := by decide +kernel

/-- Exact square sum of staircase block 27. -/
private theorem spline_square_block_27 :
    splineSquareBlock 27 = 64724531246568015845447341596185 := by decide +kernel

/-- Exact square sum of staircase block 28. -/
private theorem spline_square_block_28 :
    splineSquareBlock 28 = 52992434324061789447067787859359 := by decide +kernel

/-- Exact square sum of staircase block 29. -/
private theorem spline_square_block_29 :
    splineSquareBlock 29 = 43386668433122777066869369964437 := by decide +kernel

/-- Exact square sum of staircase block 30. -/
private theorem spline_square_block_30 :
    splineSquareBlock 30 = 35521996747334782029077642129697 := by decide +kernel

/-- Exact square sum of staircase block 31. -/
private theorem spline_square_block_31 :
    splineSquareBlock 31 = 29082951652622291211106513742151 := by decide +kernel

/-- Partition the initial sample square sum into adjacent equal blocks. -/
private theorem spline_squares_by_blocks (k : ℕ) :
    (∑ i ∈ Finset.range (256 * k), splineSample i ^ 2) =
      ∑ j ∈ Finset.range k, splineSquareBlock j := by
  induction k with
  | zero => rw [Nat.mul_zero, Finset.range_zero, Finset.sum_empty, Finset.sum_empty]
  | succ k
    ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ (f := splineSquareBlock) k]
    rfl

/-- Exact square sum of the first 8192 heights, certified by the 32
adjacent blocks. The remaining heights are unnecessary for a lower bound. -/
theorem spline_prefix_square_sum :
    (∑ i ∈ Finset.range 8192, splineSample i ^ 2) = 2603041683031632791118235272098254 := by
  rw [show (8192 : ℕ) = 256 * 32 from rfl, spline_squares_by_blocks]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 31, spline_square_block_31]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 30, spline_square_block_30]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 29, spline_square_block_29]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 28, spline_square_block_28]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 27, spline_square_block_27]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 26, spline_square_block_26]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 25, spline_square_block_25]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 24, spline_square_block_24]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 23, spline_square_block_23]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 22, spline_square_block_22]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 21, spline_square_block_21]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 20, spline_square_block_20]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 19, spline_square_block_19]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 18, spline_square_block_18]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 17, spline_square_block_17]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 16, spline_square_block_16]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 15, spline_square_block_15]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 14, spline_square_block_14]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 13, spline_square_block_13]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 12, spline_square_block_12]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 11, spline_square_block_11]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 10, spline_square_block_10]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 9, spline_square_block_9]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 8, spline_square_block_8]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 7, spline_square_block_7]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 6, spline_square_block_6]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 5, spline_square_block_5]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 4, spline_square_block_4]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 3, spline_square_block_3]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 2, spline_square_block_2]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 1, spline_square_block_1]
  rw [Finset.sum_range_succ (f := splineSquareBlock) 0, spline_square_block_0]
  norm_num only [Finset.range_zero, Finset.sum_empty]

/-- Exact square sum of the remaining 128 cubic-region samples after the first 8192 cells. -/
theorem spline_cubic_suffix_sq :
    (∑ j ∈ Finset.range 128, splineSample (8192 + j) ^ 2) = 12500336978143362172308119665395 := by
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
