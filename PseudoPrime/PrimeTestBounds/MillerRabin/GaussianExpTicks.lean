/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianDirectMiddleExp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PseudoPrime.Analysis.ExponentialFixedPointUpperBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Reduced exponential bounds at a selectable integer scale -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Accumulate each Taylor term once and keep the sum of the preceding terms. -/
private def expTaylorAccum (next : ℕ → ℕ → ℕ) (initial : ℕ) : ℕ → ℕ × ℕ
  | 0 => (initial, 0)
  | j + 1 =>
    let p := expTaylorAccum next initial j
    (next j p.1, p.2 + p.1)

/-- The accumulator agrees with the term recurrence and its partial sum. -/
private theorem exp_taylor_accum_eq (next : ℕ → ℕ → ℕ) (f : ℕ → ℕ)
    (hf : ∀ j, f (j + 1) = next j (f j)) (n : ℕ) :
    expTaylorAccum next (f 0) n = (f n, ∑ j ∈ Finset.range n, f j) := by
  induction n with
  | zero => simp only [expTaylorAccum, Finset.range_zero, Finset.sum_empty]
  | succ n ih => simp only [expTaylorAccum, ih, Finset.sum_range_succ, hf]

/-- Round the next scaled Taylor term down by natural division. -/
private def expLowerStep (a b j x : ℕ) : ℕ :=
  x * a / (b * (j + 1))

/-- Round the next scaled Taylor term up by ceiling division. -/
private def expUpperStep (a b j x : ℕ) : ℕ :=
  (x * a + b * (j + 1) - 1) / (b * (j + 1))

/-- The scaled lower and upper Taylor sums at the reduced nonnegative argument. -/
private def expTickSeed (scale n a b : ℕ) : Analysis.IntegerInterval :=
  let L := expTaylorAccum (expLowerStep a b) scale n
  let U := expTaylorAccum (expUpperStep a b) scale n
  ⟨L.2, (U.2 + 2 * U.1 : ℕ)⟩

/-- The shared recurrence computes the existing lower and upper Taylor sums. -/
private theorem exp_tick_seed_eq (scale n a b : ℕ) :
    expTickSeed scale n a b =
      ⟨Analysis.expFixedPointLowerSum a b scale n, Analysis.expFixedPointUpperSum a b scale n⟩ := by
  have hl :=
    exp_taylor_accum_eq (expLowerStep a b) (Analysis.expFixedPointLowerTerm a b scale) (fun _ ↦ rfl)
      n
  have hu :=
    exp_taylor_accum_eq (expUpperStep a b) (Analysis.expFixedPointUpperTerm a b scale) (fun _ ↦ rfl)
      n
  change expTaylorAccum (expLowerStep a b) scale n = _ at hl
  change expTaylorAccum (expUpperStep a b) scale n = _ at hu
  simp only [expTickSeed, hl, hu, Analysis.expFixedPointLowerSum, Analysis.expFixedPointUpperSum]

/-- For a positive scale and reduced argument at most one half, both sums
bound the exponential. The first omitted term controls the geometric remainder. -/
private theorem exp_tick_seed_sound {scale : ℕ} (hs₀ : 0 < scale) (n a b : ℕ) (hb : 0 < b)
    (h : (a : ℝ) / b ≤ 1 / 2) :
    (expTickSeed scale n a b).Contains scale (Real.exp ((a : ℝ) / b)) := by
  have hs : (0 : ℝ) < scale := Nat.cast_pos.mpr hs₀
  have hsize : ((a : ℝ) / b) / (n + 1 : ℕ) ≤ 1 / 2 := by
    have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos _)
    exact (div_le_self (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hn).trans h
  exact
    ⟨(div_le_iff₀ hs).mpr
        (by
          simpa only [exp_tick_seed_eq, Int.cast_natCast, mul_comm] using
            Analysis.expFixedPointLowerSum_le_exp a b scale n),
      (le_div_iff₀ hs).mpr
        (by
          simpa only [exp_tick_seed_eq, Int.cast_natCast, mul_comm] using
            Analysis.expFixedPointUpperSum_ge_exp a b scale n hb hsize)⟩

/-- Enclose a nonnegative rational argument by raising the reduced enclosure to the 64th power. -/
public def gaussianExpTicks (scale n : ℕ) (t : ℚ) : Analysis.IntegerInterval :=
  gaussianMidExpFold scale 64 ⟨scale, scale⟩ (expTickSeed scale n t.num.natAbs (64 * t.den))

/-- For a rational argument in [0,16], the binary interval evaluation encloses its exponential. -/
public theorem gaussian_exp_ticks_sound {scale : ℕ} (hs₀ : 0 < scale) (n : ℕ) {t : ℚ} (ht : 0 ≤ t)
    (htmax : t ≤ 16) : (gaussianExpTicks scale n t).Contains scale (Real.exp (t : ℝ)) := by
  have hnum : 0 ≤ t.num := Rat.num_nonneg.mpr ht
  have hden : 0 < 64 * t.den := Nat.mul_pos (by decide) t.den_pos
  have htR : (t : ℝ) ≤ 16 := by exact_mod_cast htmax
  have hx : (t.num.natAbs : ℝ) / ((64 * t.den : ℕ) : ℝ) = (t : ℝ) / 64 := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum]
    simp only [Nat.cast_mul, Nat.cast_ofNat, Rat.cast_def, div_div]
    rw [mul_comm (64 : ℝ)]
  have hseed :=
    exp_tick_seed_sound hs₀ n t.num.natAbs (64 * t.den) hden
      (by
        rw [hx]
        linarith only [htR])
  have hG : (0 : ℤ) < (scale : ℤ) := Nat.cast_pos.mpr hs₀
  have hs : (0 : ℝ) < scale := Nat.cast_pos.mpr hs₀
  have hone : (Analysis.IntegerInterval.mk scale scale).Contains scale 1 := by
    simp only [Analysis.IntegerInterval.Contains, Int.cast_natCast, div_self hs.ne', le_refl,
      and_self]
  have hf := gaussian_mid_exp_fold_contains hG 64 hone hseed
  have he : (64 : ℝ) * ((t : ℝ) / 64) = (t : ℝ) := by
    rw [mul_comm, div_mul_cancel₀ _ (by norm_num only)]
  simpa only [gaussianExpTicks, hx, one_mul, ← Real.exp_natCast_mul, Nat.cast_ofNat, he] using hf

/-- Enclose a signed exponent, using a reciprocal for the negative case. -/
private def expSignedTicks (s : ℕ) (t : ℚ) (I : Analysis.IntegerInterval) :
    Analysis.IntegerInterval :=
  if 0 ≤ t then I else gaussianMidScaledInv s 1 I

/-- For absolute argument at most 16 and positive input ticks, the signed enclosure is sound. -/
private theorem exp_signed_ticks_sound {s : ℕ} (hs : 0 < s) (n : ℕ) {t : ℚ} (ht : |t| ≤ 16)
    (hp : 0 < (gaussianExpTicks s n |t|).lower) :
    (expSignedTicks s t (gaussianExpTicks s n |t|)).Contains s (Real.exp (t : ℝ)) := by
  unfold expSignedTicks
  split
  · rename_i h
    rw [abs_of_nonneg h]
    exact gaussian_exp_ticks_sound hs n h ((le_abs_self t).trans ht)
  · rename_i h
    have hn : 0 ≤ -t := neg_nonneg.mpr (le_of_not_ge h)
    have hh := gaussian_exp_ticks_sound hs n hn ((neg_le_abs t).trans ht)
    have hl : 0 < (gaussianExpTicks s n (-t)).lower := by
      simpa only [abs_of_neg (lt_of_not_ge h)] using hp
    have hv :=
      gaussian_mid_scaled_inv (Nat.cast_pos.mpr hs : (0 : ℤ) < (s : ℤ)) (by decide : (0 : ℤ) ≤ 1) hl
        hh
    rw [abs_of_neg (lt_of_not_ge h)]
    simpa only [Int.cast_one, Rat.cast_neg, one_div, ← Real.exp_neg, neg_neg] using hv

/-- Lower rational endpoint at the selected scale and Taylor order.
The quotient turns lower ticks into a bound usable in a logarithm test. -/
private def expTickLow (s n : ℕ) (x : ℚ) : ℚ :=
  ((gaussianExpTicks s n x).lower : ℚ) / s

/-- Upper rational endpoint at the same scale. The second logarithm can
use this rational bound directly as its next argument, with no extra rounding. -/
private def expTickHigh (s n : ℕ) (x : ℚ) : ℚ :=
  ((gaussianExpTicks s n x).upper : ℚ) / s

/-- At any nonnegative argument up to 16, dividing both tick endpoints
by the positive scale gives certified rational bounds for the exponential. -/
private theorem exp_tick_bounds {s : ℕ} (hs : 0 < s) (n : ℕ) {x : ℚ} (hx : 0 ≤ x) (hu : x ≤ 16) :
    (expTickLow s n x : ℝ) ≤ Real.exp (x : ℝ) ∧ Real.exp (x : ℝ) ≤ (expTickHigh s n x : ℝ) := by
  simpa only [expTickLow, expTickHigh, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
    Analysis.IntegerInterval.Contains, Int.cast_natCast] using gaussian_exp_ticks_sound hs n hx hu

/-- An upper exponential bound at half the argument certifies a lower
bound on twice the logarithm. Exponential positivity supplies the log domain. -/
private theorem twice_log_lower {s n : ℕ} (hs : 0 < s) {a l : ℚ} (ha : 0 ≤ a / 2) (ha' : a / 2 ≤ 16)
    (h : expTickHigh s n (a / 2) ≤ l) : (a : ℝ) ≤ 2 * Real.log (l : ℝ) := by
  have he := (exp_tick_bounds hs n ha ha').2.trans (Rat.cast_le.mpr h)
  have hl := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le he)).mpr he
  rw [Rat.cast_div, Rat.cast_ofNat] at hl
  linarith only [hl]

/-- A lower exponential bound at half the argument certifies the upper
endpoint for twice the logarithm of a positive radius. -/
private theorem twice_log_upper {s n : ℕ} (hs : 0 < s) {u b : ℚ} (hu : 0 < u) (hb : 0 ≤ b / 2)
    (hb' : b / 2 ≤ 16) (h : u ≤ expTickLow s n (b / 2)) : 2 * Real.log (u : ℝ) ≤ (b : ℝ) := by
  have he := (Rat.cast_le (K := ℝ)).mpr h
  have hl :=
    (Real.log_le_iff_le_exp (Rat.cast_pos.mpr hu)).mpr (he.trans (exp_tick_bounds hs n hb hb').1)
  rw [Rat.cast_div, Rat.cast_ofNat] at hl
  linarith only [hl]

/-- Check both logarithmic endpoints using one upper and one lower exponential
test. The domain checks cover both reduced arguments. -/
private def twiceLogCheck (s n : ℕ) (l u a b : ℚ) : Bool :=
  decide
    (0 < u ∧
      0 ≤ a / 2 ∧
      a / 2 ≤ 16 ∧
      0 ≤ b / 2 ∧ b / 2 ≤ 16 ∧ expTickHigh s n (a / 2) ≤ l ∧ u ≤ expTickLow s n (b / 2))

/-- The left and right logarithmic endpoints follow from the opposite
exponential comparisons. The two radii need not be equal. -/
private theorem twice_log_sound {s n : ℕ} (hs : 0 < s) {l u a b : ℚ}
    (h : twiceLogCheck s n l u a b = true) :
    (a : ℝ) ≤ 2 * Real.log (l : ℝ) ∧ 2 * Real.log (u : ℝ) ≤ (b : ℝ) := by
  obtain ⟨hu, ha, ha', hb, hb', hlo, hhi⟩ := of_decide_eq_true h
  exact ⟨twice_log_lower hs ha ha' hlo, twice_log_upper hs hu hb hb' hhi⟩

/-- Bound the nested logarithm by using the exact rational upper tick
for exp c as the second reduced argument. -/
private def logLogCheck (s n : ℕ) (u c : ℚ) : Bool :=
  let m := expTickHigh s n c
  decide (0 ≤ c ∧ c ≤ 16 ∧ 0 ≤ m / 2 ∧ m / 2 ≤ 16 ∧ expTickHigh s n (m / 2) ≤ u)

/-- Two outward upper bounds prove the lower bound on the nested logarithm.
The first exponential stays positive, so the second logarithm is defined. -/
private theorem log_log_sound {s n : ℕ} (hs : 0 < s) {u c : ℚ} (h : logLogCheck s n u c = true) :
    (c : ℝ) ≤ Real.log (2 * Real.log (u : ℝ)) := by
  obtain ⟨hc, hc', hm, hm', hhi⟩ := of_decide_eq_true h
  have he := (exp_tick_bounds hs n hc hc').2.trans (twice_log_lower hs hm hm' hhi)
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le he)).mpr he

end PseudoPrime.PrimeTestBounds.MillerRabin
