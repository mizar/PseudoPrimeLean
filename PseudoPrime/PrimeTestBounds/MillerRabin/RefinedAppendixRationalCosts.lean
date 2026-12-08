/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixFourierBudget
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCurvatureBound
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixSlopeJumps
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineBernsteinBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineEnvelope

/-! # Rational cell costs for the Appendix A Fourier bound -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The four clipped controls computed with exact rational arithmetic. -/
def refinedClipControlsRat (j : ℕ) (x y : ℚ) : ℚ × ℚ × ℚ × ℚ :=
  let (a, b, c, d) := refinedSplineControls j
  let control (p q r : ℚ) := ratLowerControl (ratCubicBlossom a b c d p q r)
  (control x x x, control x x y, control x y y, control y y y)

private def castClipRow (c : ℚ × ℚ × ℚ × ℚ) : ℝ × ℝ × ℝ × ℝ :=
  (c.1, c.2.1, c.2.2.1, c.2.2.2)

private theorem refined_clip_controls_cast (j : ℕ) (x y : ℚ) :
    castClipRow (refinedClipControlsRat j x y) = refinedClipControls j x y := by
  rcases he : refinedSplineControls j with ⟨a, b, c, d⟩
  simp only [castClipRow, refinedClipControlsRat, refinedClipControls, he, rat_lower_control_cast,
    rat_cubic_blossom_cast, Rat.cast_intCast]

/-- The rational curvature budget avoids real arithmetic in the
finite certification. -/
def refinedNegCostRat (j k : ℕ) : ℚ :=
  let n := (refinedAppendixDivisions j : ℚ)
  let c := refinedClipControlsRat j (k / n) ((k + 1) / n)
  (3 / ((1 / (10240 * n)) * (6 * 10240 * (10 ^ 15) ^ 2))) *
    (|(c.2.2.1 - c.2.1) - (c.2.1 - c.1)| + |(c.2.2.2 - c.2.2.1) - (c.2.2.1 - c.2.1)|)

/-- A rational cell curvature certificate gives the real budget used
in the integral estimates. -/
theorem refined_neg_cost_rat_cast (j k : ℕ) : (refinedNegCostRat j k : ℝ) = refinedNegCost j k := by
  have hc :=
    refined_clip_controls_cast j ((k : ℚ) / refinedAppendixDivisions j)
      (((k : ℚ) + 1) / refinedAppendixDivisions j)
  simp only [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at hc
  simp only [refinedNegCostRat, refinedNegCost, refinedNegWidth, Rat.cast_div, Rat.cast_mul,
    Rat.cast_add, Rat.cast_sub, Rat.cast_abs, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_pow, ← hc, castClipRow]

/-- Rational first and last reflected slopes used to compute jumps. -/
def refinedNegSlopesRat (j k : ℕ) : ℚ × ℚ :=
  let n := (refinedAppendixDivisions j : ℚ)
  let c := refinedClipControlsRat j (k / n) ((k + 1) / n)
  let scale := -(3 * n) / (6 * (10 ^ 15) ^ 2)
  (scale * (c.2.1 - c.1), scale * (c.2.2.2 - c.2.2.1))

/-- Both rational endpoint slopes cast to the actual real extensions. -/
theorem refined_neg_slopes_rat_cast (j k : ℕ) :
    ((refinedNegSlopesRat j k).1 : ℝ) = refinedNegSlope j k 0 ∧
      ((refinedNegSlopesRat j k).2 : ℝ) = refinedNegSlope j k 1 := by
  have hc :=
    refined_clip_controls_cast j ((k : ℚ) / refinedAppendixDivisions j)
      (((k : ℚ) + 1) / refinedAppendixDivisions j)
  simp only [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at hc
  obtain ⟨h₀, h₁⟩ := refined_neg_slope_endpoints j k
  rw [h₀, h₁]
  simp only [refinedNegSlopesRat, Rat.cast_div, Rat.cast_neg, Rat.cast_pow, Rat.cast_mul,
    Rat.cast_sub, Rat.cast_natCast, Rat.cast_ofNat, ← hc, castClipRow, and_self]

/-- Sum the rational costs of the complete negative cells and the
cell truncated at zero. -/
def refinedNegCurvatureRat : ℚ :=
  (∑ j ∈ Finset.range 66559,
      ∑ k ∈ Finset.range (refinedAppendixDivisions j), refinedNegCostRat j k) +
    refinedNegCostRat 66559 0

/-- Total rational jump at the negative support boundary, between
subcells of the same parent, and between consecutive parents.
The jump at zero has its own estimate. -/
def refinedNegJumpsRat : ℚ :=
  |(refinedNegSlopesRat 0 0).1| +
    ∑ j ∈ Finset.range 66559,
      ((∑ k ∈ Finset.range (refinedAppendixDivisions j - 1),
          |(refinedNegSlopesRat j k).2 - (refinedNegSlopesRat j (k + 1)).1|) +
        |(refinedNegSlopesRat j (refinedAppendixDivisions j - 1)).2 -
            (refinedNegSlopesRat (j + 1) 0).1|)

/-- The negative-side rational jump certificate equals the sum of the
actual differences of the reflected endpoint extensions. -/
theorem refined_neg_jumps_rat_cast : (refinedNegJumpsRat : ℝ) = refinedNegJumpSum := by
  simp only [refinedNegJumpsRat, refinedNegJumpSum, Rat.cast_add, Rat.cast_sum, Rat.cast_abs,
    Rat.cast_sub, (refined_neg_slopes_rat_cast _ _).1, (refined_neg_slopes_rat_cast _ _).2]

/-- The rational negative mass allowance for a single clipped subcell. -/
def refinedNegMassRat (j k : ℕ) : ℚ :=
  let n := (refinedAppendixDivisions j : ℚ)
  let c := refinedClipControlsRat j (k / n) ((k + 1) / n)
  (1 / (10240 * n)) / (6 * 10240 * (10 ^ 15) ^ 2) * ((|c.1| + |c.2.1| + |c.2.2.1| + |c.2.2.2|) / 4)

/-- Casting the exact negative mass cost gives the real integral allowance. -/
private theorem negative_mass_cast (j k : ℕ) :
    (refinedNegMassRat j k : ℝ) = refinedNegMassCost j k := by
  have hc :=
    refined_clip_controls_cast j ((k : ℚ) / refinedAppendixDivisions j)
      (((k : ℚ) + 1) / refinedAppendixDivisions j)
  simp only [Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at hc
  simp only [refinedNegMassRat, refinedNegMassCost, refinedNegWidth, Rat.cast_abs, Rat.cast_add,
    Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, Rat.cast_pow, ← hc,
    castClipRow]

/-- The unsigned sum of the four positive controls, with the
normalizing factor applied in the rational field. -/
def refinedPosMassRat (j : ℕ) : ℚ :=
  let (a, b, c, d) := refinedSplineControls j
  (|(a : ℚ)| + |(b : ℚ)| + |(c : ℚ)| + |(d : ℚ)|) / (24 * 10240 ^ 2 * (10 ^ 15) ^ 2)

private theorem positive_mass_cast (j : ℕ) : (refinedPosMassRat j : ℝ) = refinedPosMassCost j := by
  rcases he : refinedSplineControls j with ⟨a, b, c, d⟩
  simp only [refinedPosMassRat, refinedPosMassCost, he, Rat.cast_div, Rat.cast_add, Rat.cast_abs,
    Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_mul]

/-- The mass certificate uses rational cell costs on both sides. -/
def refinedEnvelopeMassRat : ℚ :=
  ((∑ j ∈ Finset.range 66559,
        ∑ k ∈ Finset.range (refinedAppendixDivisions j), refinedNegMassRat j k) +
      refinedNegMassRat 66559 0) +
    ∑ k ∈ Finset.range 512001, refinedPosMassRat (66559 + k)

/-- A rational certificate for the mass yields the real control sum. -/
theorem refined_envelope_mass_rat_cast :
    (refinedEnvelopeMassRat : ℝ) =
      ((∑ j ∈ Finset.range 66559,
            ∑ k ∈ Finset.range (refinedAppendixDivisions j), refinedNegMassCost j k) +
          refinedNegMassCost 66559 0) +
        ∑ k ∈ Finset.range 512001, refinedPosMassCost (66559 + k) := by
  simp only [refinedEnvelopeMassRat, Rat.cast_sum, Rat.cast_add, negative_mass_cast,
    positive_mass_cast]

/-- An integer positive curvature sum and rational negative costs and
mass imply the real bound used in the Fourier estimate. -/
theorem refined_fourier_budget_of_rational {S : ℝ}
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (hp :
      (∑ k ∈ Finset.range 512000, refinedPosCostInt (66560 + k)) ≤ 3244573387489638325410718744782)
    (hn : refinedNegCurvatureRat ≤ 325 / 1000) (hj : refinedNegJumpsRat ≤ 5 / 1000)
    (hm : refinedEnvelopeMassRat ≤ 10951 / 1000) :
    refinedRefDerivativeBudget S + refinedRefMassBudget / 4 ≤ 1900 / 231 := by
  refine
    refined_fourier_budget_of_cell_bounds S hcontrols (refined_pos_cost_of_integer hcontrols hp) ?_
      ?_ ?_
  · have h : (refinedNegCurvatureRat : ℝ) ≤ ((325 / 1000 : ℚ) : ℝ) := by exact_mod_cast hn
    simpa only [refinedNegCurvatureRat, Rat.cast_sum, Rat.cast_add, refined_neg_cost_rat_cast,
      Rat.cast_div, Rat.cast_ofNat] using h
  · have h : (refinedNegJumpsRat : ℝ) ≤ ((5 / 1000 : ℚ) : ℝ) := by exact_mod_cast hj
    simpa only [refined_neg_jumps_rat_cast, Rat.cast_div, Rat.cast_ofNat] using h
  · have h : (refinedEnvelopeMassRat : ℝ) ≤ ((10951 / 1000 : ℚ) : ℝ) := by exact_mod_cast hm
    simpa only [refined_envelope_mass_rat_cast, Rat.cast_div, Rat.cast_ofNat] using h

end PseudoPrime.PrimeTestBounds.MillerRabin
