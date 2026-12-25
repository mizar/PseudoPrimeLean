/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.OptimalDensity
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import PseudoPrime.Analysis.PreciseLogBounds

/-! # Logarithmic cell moments of the 48-bin averaging density -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Proposed values for 10^14 times log(48/k) + 3/2, with the scale
applied to the entire sum. The zero slot is masked by k². -/
private def logTick (k : ℕ) : ℕ :=
  #[0, 537120101090789, 467805383034795, 427258872223978, 398490664978800, 376176309847379,
          357944154167984, 342529086185258, 329175946922806, 317397643357167, 306861591791385,
          297330573810952, 288629436111989, 280625165344635, 273214368129263, 266315080980568,
          259861228866811, 253798766685168, 248082925301173, 242676203174145, 237546873735390,
          232667857318447, 228015855754958, 223570679497874, 219314718055995, 215232518603969,
          211310447288641, 207536414490356, 203899650073269, 200390518092142, 197000362924574,
          193721380642274, 190546510810816, 187469344944141, 184484048629173, 181585294941848,
          178768207245178, 176028309826367, 173361485118151, 170763936477824, 168232155679395,
          165762894420358, 163353139262452, 161000089521433, 158701137698963, 156453852113757,
          154255961441880, 152105340919783, 150000000000000][k]?.getD
    0

/-- Certify the rounded logarithm within five units of the common grid.
The number of binary shifts is computed separately for each argument. -/
private def logTickCheck (k : ℕ) : Bool :=
  decide (5 ≤ logTick k) &&
    Analysis.rationalPreciseLogCheck (48 / k) ((48 / k).log2 + 1) 52
      (↑(logTick k - 5) / 10 ^ 14 - 3 / 2) (↑(logTick k + 5) / 10 ^ 14 - 3 / 2)

/-- Check the 48 logarithms once, independently of the bin weights. -/
private theorem log_ticks : ∀ i : Fin 48, logTickCheck (i.val + 1) = true := by
  decide +kernel

/-- Each positive distance k up to 48 has a nonnegative lower tick and
a certified upper tick for the shifted logarithm. -/
private theorem log_tick_bounds {k : ℕ} (hk : 1 ≤ k) (hu : k ≤ 48) :
    (↑(logTick k - 5) : ℝ) / 10 ^ 14 ≤ Real.log (48 / k) + 3 / 2 ∧
      Real.log (48 / k) + 3 / 2 ≤ (↑(logTick k + 5) : ℝ) / 10 ^ 14 := by
  have h := log_ticks ⟨k - 1, (Nat.sub_lt hk Nat.one_pos).trans_le hu⟩
  simp only [Nat.sub_add_cancel hk, logTickCheck, Bool.and_eq_true_iff] at h
  have he := Analysis.rational_precise_log_check_sound h.2
  simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_sub, Rat.cast_pow] at he
  constructor <;> linarith only [he.1, he.2]

/-- Twice the primitive used for the logarithmic moment at distance k.
For the first moment use the negative log, for the second its square.
The k² factor assigns value zero at the origin. -/
@[expose]
noncomputable def logCell (sq : Bool) (k : ℕ) : ℝ :=
  let u := Real.log (48 / k) + 3 / 2
  (k : ℝ) ^ 2 * (if sq then u ^ 2 + 5 / 4 else u)

/-- Integer polynomial giving a lower or upper cell ordinate when t
is the corresponding tick. Both moments use the same denominator 10^28. -/
private def tickCell (sq : Bool) (k t : ℕ) : ℕ :=
  k ^ 2 * (if sq then t ^ 2 + 125 * 10 ^ 26 else t * 10 ^ 14)

/-- Evaluate the two polynomial choices after division by the common
scale. This converts monotonicity on the tick interval to real bounds. -/
private theorem tick_cell_cast (sq : Bool) (k t : ℕ) :
    (tickCell sq k t : ℝ) / 10 ^ 28 =
      (k : ℝ) ^ 2 * (if sq then ((t : ℝ) / 10 ^ 14) ^ 2 + 5 / 4 else (t : ℝ) / 10 ^ 14) := by
  cases sq <;>
    norm_num only [tickCell, Bool.false_eq_true, ite_false, ite_true, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_add, Nat.cast_ofNat] <;>
    ring

/-- The shifted logarithm and its square lie between the two grid
polynomials for every usable distance, including the two diagonal corners. -/
private theorem log_cell_bounds (sq : Bool) {k : ℕ} (hu : k ≤ 48) :
    (tickCell sq k (logTick k - 5) : ℝ) / 10 ^ 28 ≤ logCell sq k ∧
      logCell sq k ≤ (tickCell sq k (logTick k + 5) : ℝ) / 10 ^ 28 := by
  rw [tick_cell_cast, tick_cell_cast, logCell]
  rcases Nat.eq_zero_or_pos k with h | h
  · rw [h, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_mul, zero_mul]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨hl, hh⟩ := log_tick_bounds h hu
  have hp : 0 ≤ (↑(logTick k - 5) : ℝ) / 10 ^ 14 :=
    div_nonneg (Nat.cast_nonneg _) (by norm_num only)
  cases sq
  · exact ⟨mul_le_mul_of_nonneg_left hl (sq_nonneg _), mul_le_mul_of_nonneg_left hh (sq_nonneg _)⟩
  · exact
      ⟨mul_le_mul_of_nonneg_left (add_le_add_left (pow_le_pow_left₀ hp hl 2) _) (sq_nonneg _),
        mul_le_mul_of_nonneg_left (add_le_add_left (pow_le_pow_left₀ (hp.trans hl) hh 2) _)
          (sq_nonneg _)⟩

/-- Distance between two bin indices. Taking the maximum of the two
truncated differences avoids a separate case on their order. -/
@[expose]
def binDistance (i j : ℕ) : ℕ :=
  max (i - j) (j - i)

/-- Bounding each index by n bounds the reflected distance by n too. -/
private theorem distance_le {i j n : ℕ} (hi : i ≤ n) (hj : j ≤ n) : binDistance i j ≤ n := by
  exact max_le ((Nat.sub_le i j).trans hi) ((Nat.sub_le j i).trans hj)

/-- The second difference at distance k, with even reflection at zero.
The factor one half restores the normalization of the two primitives. -/
@[expose]
noncomputable def logDifference (sq : Bool) (k : ℕ) : ℝ :=
  (logCell sq (k + 1) + logCell sq (binDistance k 1) - 2 * logCell sq k) / 2

/-- Choose the upper or lower grid polynomial at one corner. -/
private def tickAt (sq upper : Bool) (k : ℕ) : ℕ :=
  tickCell sq k (if upper then logTick k + 5 else logTick k - 5)

/-- A signed numerator for one side of the second difference.
Use the opposite rounding direction on the subtracted middle term. -/
private def tickDifference (sq upper : Bool) (k : ℕ) : ℤ :=
  (tickAt sq upper (k + 1) : ℤ) + tickAt sq upper (binDistance k 1) - 2 * tickAt sq (!upper) k

/-- A distance between two bin indices has both neighbors within
the table. Even reflection at zero selects distance one twice. -/
private theorem tick_difference_bounds (sq : Bool) {k : ℕ} (hk : k < 48) :
    (tickDifference sq false k : ℝ) / (2 * 10 ^ 28) ≤ logDifference sq k ∧
      logDifference sq k ≤ (tickDifference sq true k : ℝ) / (2 * 10 ^ 28) := by
  have hd : binDistance k 1 ≤ 48 := distance_le hk.le (by decide)
  have ha := log_cell_bounds sq hk
  have hb := log_cell_bounds sq hd
  have hc := log_cell_bounds sq hk.le
  simp only [logDifference, tickDifference, tickAt, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_false, ite_true, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, Int.cast_ofNat]
  constructor
  · linarith only [ha.1, hb.1, hc.2]
  · linarith only [ha.2, hb.2, hc.1]

/-- The bin mean is monotone under pointwise bounds on the 48 by 48 cells,
since each product of bin masses is nonnegative. -/
private theorem bin_mean_mono {f g : ℕ → ℕ → ℝ} (h : ∀ i j, i < 48 → j < 48 → f i j ≤ g i j) :
    binMean f ≤ binMean g := by
  apply div_le_div_of_nonneg_right _ (by norm_num only : (0 : ℝ) ≤ 10 ^ 10)
  refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
  exact
    mul_le_mul_of_nonneg_left (h i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- The two discrete logarithmic statistics. For false this is the mean
negative log distance and for true the mean squared log distance. -/
@[expose]
noncomputable def logStatistic (sq : Bool) : ℝ :=
  binMean (fun i j ↦ logDifference sq (binDistance i j))

/-- Exact integer numerator for the chosen side of the bin average.
All corners have the common scale 2 times 10^28 before normalization. -/
private def tickSum (sq upper : Bool) : ℤ :=
  ∑ i ∈ Finset.range 48,
    ∑ j ∈ Finset.range 48, (binMass i : ℤ) * binMass j * tickDifference sq upper (binDistance i j)

/-- Pull the common scale outside both sums to reduce the real
comparison to an integer computation. -/
private theorem tick_sum_cast (sq upper : Bool) :
    (tickSum sq upper : ℝ) / (2 * 10 ^ 38) =
      binMean (fun i j ↦ (tickDifference sq upper (binDistance i j) : ℝ) / (2 * 10 ^ 28)) := by
  simp only [tickSum, binMean, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ← mul_div_assoc,
    ← Finset.sum_div]
  ring

/-- The lower and upper tick sums enclose the real statistic.
Every pair of indices has distance at most 47. -/
private theorem log_stat_bounds (sq : Bool) :
    (tickSum sq false : ℝ) / (2 * 10 ^ 38) ≤ logStatistic sq ∧
      logStatistic sq ≤ (tickSum sq true : ℝ) / (2 * 10 ^ 38) := by
  have hd {i j : ℕ} (hi : i < 48) (hj : j < 48) : binDistance i j < 48 :=
    Nat.lt_succ_of_le (distance_le (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj))
  rw [tick_sum_cast, tick_sum_cast]
  constructor
  · exact bin_mean_mono fun _ _ hi hj ↦ (tick_difference_bounds sq (hd hi hj)).1
  · exact bin_mean_mono fun _ _ hi hj ↦ (tick_difference_bounds sq (hd hi hj)).2

/-- The two integer sums give a narrow interval for the negative log
moment. Its upper endpoint is combined with the lower bound on gamma. -/
theorem first_log_stat : 1.74826986 ≤ logStatistic false ∧ logStatistic false ≤ 1.748269869 := by
  have h := log_stat_bounds false
  have hl : tickSum false false = 349653973545779321917966800000000000000 := by decide +kernel
  have hu : tickSum false true = 349653973555429235317574800000000000000 := by decide +kernel
  rw [hl, hu, Int.cast_ofNat, Int.cast_ofNat] at h
  constructor <;> linarith only [h.1, h.2]

/-- Only an upper bound on the second moment is needed, since the
square of the first moment will be subtracted in the variance. -/
theorem second_log_stat : logStatistic true ≤ 4.285732 := by
  have h := (log_stat_bounds true).2
  have hu : tickSum true true = 857146271054525891508161605380830934076 := by decide +kernel
  rw [hu, Int.cast_ofNat] at h
  linarith only [h]

/-- Logarithmic shift for the chosen histogram. The first statistic
uses the negative logarithm, so Euler's constant is subtracted from it. -/
@[expose]
noncomputable def densityShift : ℝ :=
  logStatistic false - Real.eulerMascheroniConstant

/-- Variance correction in the averaged bound. Subtract the square
of the log mean and the universal Mellin contribution π²/12. -/
@[expose]
noncomputable def densityVariance : ℝ :=
  logStatistic true - logStatistic false ^ 2 - Real.pi ^ 2 / 12

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
