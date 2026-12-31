/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.PrincipalLog

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalWeightUpper
public import PseudoPrime.Analysis.ExponentialFixedPointShort
public import PseudoPrime.Analysis.ExponentialFixedPointConversions

/-! # Rational upper certificates for principal weights -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- An upper bound for the principal weight at natural index `index` and cutoff `cut`.
The log interval `lo, hi` uses binary normalization `j`. Its endpoints, the coordinate
bounds `coordLo, coordHi` and the square-root lower bound `rootLo` are in units of
`1 / scale`. The exponential lower bound `expDen` uses billionths. The final upper
bound `weight` uses units of `1 / weightScale`. The checker requires positive scales,
index, cutoff, root and exponential bounds for both principal sums. -/
structure UpperRow (scale weightScale : ℕ) where
  cut : ℕ
  index : ℕ
  j : ℕ
  lo : ℤ
  hi : ℤ
  coordLo : ℤ
  coordHi : ℕ
  rootLo : ℕ
  expDen : ℕ
  weight : ℕ
  deriving DecidableEq

variable {scale weightScale : ℕ}

/-- Use the ratio at least one so that the rational logarithm series has a
suitable power-of-two normalization on either side of the cutoff. -/
def UpperRow.logArg (r : UpperRow scale weightScale) : ℚ :=
  if r.index ≤ r.cut then (r.cut : ℚ) / r.index else (r.index : ℚ) / r.cut

/-- The lower rational coordinate implied by the stored logarithm interval. -/
def UpperRow.coordLowerBound (r : UpperRow scale weightScale) : ℚ :=
  if r.index ≤ r.cut then 567 / 200 + (27 / 25 : ℚ) * (r.lo : ℚ) / scale
  else 567 / 200 - (27 / 25 : ℚ) * (r.hi : ℚ) / scale

/-- The upper rational coordinate implied by the stored logarithm interval. -/
def UpperRow.coordUpperBound (r : UpperRow scale weightScale) : ℚ :=
  if r.index ≤ r.cut then 567 / 200 + (27 / 25 : ℚ) * (r.hi : ℚ) / scale
  else 567 / 200 - (27 / 25 : ℚ) * (r.lo : ℚ) / scale

/-- Check the logarithm interval, coordinate and root bounds, the fixed-point
exponential denominator and the final rational weight inequality. -/
def UpperRow.check (r : UpperRow scale weightScale) : Bool :=
  principalLogCheck scale r.logArg r.j 32 ((r.lo : ℚ) / scale) ((r.hi : ℚ) / scale) &&
    decide
      (0 < scale ∧
        0 < weightScale ∧
        0 < r.index ∧
        0 < r.cut ∧
        0 < r.rootLo ∧
        0 < r.expDen ∧
        -(16 * (scale : ℤ)) ≤ r.coordLo ∧
        r.coordLo ≤ 16 * (scale : ℤ) ∧
        (r.coordLo : ℚ) / scale ≤ r.coordLowerBound ∧
        r.coordUpperBound ≤ (r.coordHi : ℚ) / scale ∧
        ((r.rootLo : ℚ) / scale) ^ 2 ≤ r.index ∧
        r.expDen ≤ Analysis.expFixedPointSignedLowerShort r.coordLo scale 1000000000 32 ∧
        ((r.coordHi : ℚ) / scale) ^ 5 * ((1000000000 : ℚ) / r.expDen) /
            (120 * ((r.rootLo : ℚ) / scale)) ≤
          (r.weight : ℚ) / weightScale)

/-- For a positive cutoff and index, the checked logarithm gives both coordinate bounds.
Reversing the ratio reverses the interval endpoints in the affine formula. -/
private theorem coord_interval (r : UpperRow scale weightScale) (htR : (0 : ℝ) < r.index)
    (hXR : (0 : ℝ) < r.cut)
    (hc :
      Analysis.rationalLogIntervalCheck r.logArg r.j 32 ((r.lo : ℚ) / scale) ((r.hi : ℚ) / scale) =
        true) :
    (r.coordLowerBound : ℝ) ≤ refinedCoord ((r.index : ℝ) / r.cut) ∧
      refinedCoord ((r.index : ℝ) / r.cut) ≤ (r.coordUpperBound : ℝ) := by
  have hlog := Analysis.rationalLogIntervalCheck_sound hc
  by_cases hrev : r.index ≤ r.cut
  · simp only [UpperRow.logArg, ite_eq_left hrev, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_intCast] at hlog
    have h := target028_scaled_coord_bounds htR hXR hlog.1 hlog.2
    simpa only [UpperRow.coordLowerBound, UpperRow.coordUpperBound, ite_eq_left hrev, Rat.cast_add,
      Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_natCast,
      mul_div_assoc] using h
  · simp only [UpperRow.logArg, ite_eq_right hrev, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_intCast] at hlog
    simp only [UpperRow.coordLowerBound, UpperRow.coordUpperBound, ite_eq_right hrev, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_natCast, mul_div_assoc]
    dsimp only [refinedCoord]
    constructor <;> linarith only [hlog.1, hlog.2]

/-- The checked range of the signed coordinate gives the size condition for
the degree-32 exponential approximation after division by the positive scale. -/
private theorem exp_size {z : ℤ} (hs : 0 < scale) (hl : -(16 * (scale : ℤ)) ≤ z)
    (hu : z ≤ 16 * (scale : ℤ)) : (|(((-(-z) : ℤ) : ℝ))| / scale) / (32 + 1 : ℕ) ≤ 1 / 2 := by
  have hsR : (0 : ℝ) < scale := Nat.cast_pos.mpr hs
  have h : |(z : ℝ)| ≤ 16 * scale := abs_le.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  have h16 := (div_le_iff₀ hsR).mpr h
  simp only [neg_neg, Nat.cast_ofNat, Nat.reduceAdd]
  linarith only [h16]

/-- A positive fixed-point lower bound at the lower coordinate bounds the reciprocal
exponential at every larger coordinate by monotonicity and positive division. -/
private theorem exp_bound {z : ℤ} {D : ℕ} {x : ℝ} (hs : 0 < scale) (hD : 0 < D)
    (hl : -(16 * (scale : ℤ)) ≤ z) (hu : z ≤ 16 * (scale : ℤ))
    (hden : D ≤ Analysis.expFixedPointSignedLowerFast z scale 1000000000 32)
    (hx : (z : ℝ) / scale ≤ x) : Real.exp (-x) ≤ (1000000000 : ℝ) / D := by
  rw [Analysis.expFixedPointSignedLowerFast_eq] at hden
  have hex :=
    Analysis.exp_upper_of_signed_fixed_lower (-z) scale 1000000000 32 hs (by decide)
      (exp_size hs hl hu) (by simpa only [neg_neg] using hD.trans_le hden)
  simp only [Int.cast_neg, neg_div, neg_neg, Nat.cast_ofNat] at hex
  exact
    (Real.exp_le_exp.mpr (neg_le_neg hx)).trans
      (hex.trans
        (div_le_div_of_nonneg_left (by norm_num only) (Nat.cast_pos.mpr hD) (Nat.cast_le.mpr hden)))

/-- A checked row bounds the actual principal scaled weight. The logarithm
interval controls the coordinate, the fixed-point lower exponential controls
its reciprocal, and the positive square-root endpoint controls division. -/
theorem UpperRow.sound (r : UpperRow scale weightScale) (hc : r.check = true) :
    refinedScaledWeight r.cut r.index ≤ (r.weight : ℝ) / weightScale := by
  simp only [UpperRow.check, principal_log_eq, Analysis.exp_signed_lower_short_eq, Bool.and_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨hs, _, ht, hX, hR0, hD0, hlo, hhi, hcl, hcu, hroot, hden, hw⟩ := hc.2
  have htR : (0 : ℝ) < r.index := Nat.cast_pos.mpr ht
  have hXR : (0 : ℝ) < r.cut := Nat.cast_pos.mpr hX
  have hsR : (0 : ℝ) < scale := Nat.cast_pos.mpr hs
  have hcoord := coord_interval r htR hXR hc.1
  have hclR : (r.coordLo : ℝ) / scale ≤ refinedCoord ((r.index : ℝ) / r.cut) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hcl
    simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] at h
    exact h.trans hcoord.1
  have hcuR : refinedCoord ((r.index : ℝ) / r.cut) ≤ (r.coordHi : ℝ) / scale := by
    have h := (Rat.cast_le (K := ℝ)).mpr hcu
    simp only [Rat.cast_div, Rat.cast_natCast] at h
    exact hcoord.2.trans h
  have hrootR : (r.rootLo : ℝ) / scale ≤ Real.sqrt r.index := by
    apply (Real.le_sqrt (div_nonneg (Nat.cast_nonneg _) hsR.le) (Nat.cast_nonneg r.index)).mpr
    have h := (Rat.cast_le (K := ℝ)).mpr hroot
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow] using h
  have hexR := exp_bound hs hD0 hlo hhi hden hclR
  have hwR := (Rat.cast_le (K := ℝ)).mpr hw
  simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_mul] at hwR
  exact
    (quarter_weight_upper_any hXR htR (div_nonneg (Nat.cast_nonneg _) hsR.le) hcuR hexR
          (div_pos (Nat.cast_pos.mpr hR0) hsR) hrootR).trans
      hwR

end PseudoPrime.PrimeTestBounds.MillerRabin
