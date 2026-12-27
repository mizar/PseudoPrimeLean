/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannXi.PoissonFactors
import PseudoPrime.Analysis.MonotoneDerivativeSum
import Mathlib.Tactic.Ring

/-! # Logarithms of xi ratios along horizontal rays -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannXi

/-- Twice the logarithm of the norm of xi at displacement exp(y)
and height t. The logarithmic coordinate makes its derivative twice
the Poisson mass, an increasing sum of nonnegative functions. -/
noncomputable def logXiSquare (t y : ℝ) : ℝ :=
  2 * Real.log ‖riemannXi (horizontalPoint (Real.exp y) t)‖

/-- Logarithm of the squared distance to the copy i of a zero for
a point at displacement exp(y) and height t under RH. Differences
of these logarithms are the logarithms of the radial factors. -/
noncomputable def logDistance (t : ℝ) (i : ZeroCopy) (y : ℝ) : ℝ :=
  Real.log (Real.exp y ^ 2 + (t - i.1.im) ^ 2)

/-- Under RH the derivative with respect to log displacement y
is twice the Poisson mass. Apply the horizontal derivative theorem
and the chain rule to the exponential. -/
theorem hasDerivAt_logXiSquare (hRH : RiemannHypothesis) (t y : ℝ) :
    HasDerivAt (logXiSquare t) (2 * poissonMass (Real.exp y) t) y := by
  have h := (hasDerivAt_horizontal_logXi hRH t (Real.exp_pos y)).comp y (Real.hasDerivAt_exp y)
  rw [poissonMass, mul_comm (Real.exp y)]
  exact h.const_mul 2

/-- The derivative of a squared-distance logarithm is twice its
normalized Poisson weight. The squared displacement is positive. -/
theorem hasDerivAt_logDistance (t : ℝ) (i : ZeroCopy) (y : ℝ) :
    HasDerivAt (logDistance t i) (2 * poissonParam (Real.exp y) t i) y := by
  have hp := add_pos_of_pos_of_nonneg (sq_pos_of_pos (Real.exp_pos y)) (sq_nonneg (t - i.1.im))
  have hd := (((Real.hasDerivAt_exp y).fun_pow 2).add_const ((t - i.1.im) ^ 2)).log hp.ne'
  unfold logDistance
  rw [poissonParam, ← mul_div_assoc,
    show 2 * Real.exp y ^ 2 = 2 * Real.exp y * Real.exp y from by ring]
  simpa only [Nat.cast_two, Nat.reduceSub, pow_one] using hd

/-- The derivative summands are nonnegative, allowing lower bounds
from arbitrary finite subsets of the repeated zeros. -/
private theorem distanceSlope_nonneg (t : ℝ) (i : ZeroCopy) (y : ℝ) :
    0 ≤ 2 * poissonParam (Real.exp y) t i := by
  exact mul_nonneg zero_le_two (poissonParam_nonneg _ _ _)

/-- Each derivative summand increases with y by the corresponding
Poisson comparison and the strict increase of the exponential. -/
private theorem distanceSlope_mono (t : ℝ) (i : ZeroCopy) :
    Monotone (fun y => 2 * poissonParam (Real.exp y) t i) := by
  intro y z hyz
  exact
    mul_le_mul_of_nonneg_left (poissonParam_mono (Real.exp_pos y) (Real.exp_le_exp.mpr hyz) t i)
      zero_le_two

/-- Under RH the logarithm of the quotient of the squared xi norms
at log displacements y ≤ w is the sum of the corresponding distance
logarithm increments, including repeated zeros. Use monotone derivatives
and evaluate the derivative sum by the horizontal Poisson expansion. -/
theorem hasSum_logDistance_sub (hRH : RiemannHypothesis) (t : ℝ) {y w : ℝ} (hyw : y ≤ w) :
    HasSum (fun i => logDistance t i w - logDistance t i y)
      (logXiSquare t w - logXiSquare t y) := by
  exact
    Analysis.hasSum_increment (hasDerivAt_logXiSquare hRH t) (hasDerivAt_logDistance t)
      (fun x => (hasSum_poissonParam hRH (Real.exp_pos x) t).mul_left 2) (distanceSlope_nonneg t)
      (distanceSlope_mono t) hyw

/-- For log displacements y ≤ w, twice the change in log norm is
bounded above by the interval length times twice the final Poisson
mass. This radial growth bound uses only monotonicity under RH. -/
theorem logXiSquare_sub_le (hRH : RiemannHypothesis) (t : ℝ) {y w : ℝ} (hyw : y ≤ w) :
    logXiSquare t w - logXiSquare t y ≤ 2 * poissonMass (Real.exp w) t * (w - y) := by
  refine (Analysis.increment_bounds hyw (hasDerivAt_logXiSquare hRH t) (fun x hx => ?_)).2
  have hs := hasSum_poissonParam hRH (Real.exp_pos x) t
  have hp : 0 ≤ poissonMass (Real.exp x) t := hs.nonneg (poissonParam_nonneg _ _)
  exact
    ⟨mul_nonneg zero_le_two hp,
      mul_le_mul_of_nonneg_left (poissonMass_mono hRH (Real.exp_pos x) (Real.exp_le_exp.mpr hx.2) t)
        zero_le_two⟩

/-- For a positive displacement u the exponential of the logarithmic
distance at log u is the squared distance. This converts the series
of differences into a product of explicit factors. -/
theorem exp_logDistance {u : ℝ} (hu : 0 < u) (t : ℝ) (i : ZeroCopy) :
    Real.exp (logDistance t i (Real.log u)) = u ^ 2 + (t - i.1.im) ^ 2 := by
  rw [logDistance, Real.exp_log hu]
  exact Real.exp_log (add_pos_of_pos_of_nonneg (sq_pos_of_pos hu) (sq_nonneg _))

/-- For positive displacement u under RH, exponentiating the log
of the squared xi norm recovers that square by nonvanishing. -/
theorem exp_logXiSquare (hRH : RiemannHypothesis) {u : ℝ} (hu : 0 < u) (t : ℝ) :
    Real.exp (logXiSquare t (Real.log u)) = ‖riemannXi (horizontalPoint u t)‖ ^ 2 := by
  rw [logXiSquare, Real.exp_log hu, two_mul, Real.exp_add,
    Real.exp_log (norm_pos_iff.mpr (horizontalPoint_ne hRH hu t)), sq]

end PseudoPrime.AnalyticNumberTheory.RiemannXi
