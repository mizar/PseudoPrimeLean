/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.LogWeightedDoubleSum
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortIntegrated
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # Exact logarithmic prime-power sums on an affine cell -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Signed Mangoldt mass of v on the logarithmic interval (a,b]. A prime
power at the shared endpoint is counted only by the cell to its left. -/
@[expose]
noncomputable def logCellMass (v : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊,
    2 * (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * v (Real.log n)

/-- The normalized psi error at height t with an arbitrary additive shift.
A zero shift applies before the transition, and log(2π) after it. -/
@[expose]
noncomputable def shiftedPsiError (c t : ℝ) : ℝ :=
  (Chebyshev.psi (Real.exp t) - Real.exp t + c) / Real.exp (t / 2)

/-- The elementary primitive of the expected prime density on an affine
piece with slope m and value x at t. Only endpoint differences are used. -/
@[expose]
noncomputable def cellMain (m t x : ℝ) : ℝ :=
  4 * Real.exp (t / 2) * (x - 2 * m)

/-- The signed endpoint correction of the second partial summation. When
two affine pieces agree, only the slope jump in the integrated term remains. -/
@[expose]
noncomputable def cellCorrection (c m t x : ℝ) : ℝ :=
  2 * shiftedPsiError c t * x - integratedPsiError c t * (2 * m - x)

/-- For any smooth weight with first and second derivatives g and h and
a primitive F of exp times the weight, compute the primitive of the smooth
term subtracted from the logarithmic Mangoldt sum. -/
private theorem smooth_primitive {f g h F : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (h t) t) (hF : ∀ t, HasDerivAt F (Real.exp t * f t) t) (c t : ℝ) :
    HasDerivAt (fun u ↦ (Real.exp u - c * u) * g u - (Real.exp u - c) * f u + F u)
      ((Real.exp t - c * t) * h t) t := by
  have ha := (Real.hasDerivAt_exp t).sub ((hasDerivAt_id' t).const_mul c)
  have hb := (Real.hasDerivAt_exp t).sub_const c
  have hd := (((ha.mul (hg t)).sub (hb.mul (hf t))).add (hF t))
  simp only [Pi.sub_apply] at hd
  convert hd using 1
  ring

/-- Separate the smooth integral from the remainder in double partial
summation. The signed shift c occurs both in the boundary and in the
integrated error, so it does not change the original sum. -/
private theorem shifted_double_sum {a b : ℝ} (hab : a ≤ b) (c : ℝ) {f g h F : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t) (hh : Continuous h)
    (hF : ∀ t, HasDerivAt F (Real.exp t * f t) t) :
    let J := fun t ↦ AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum (Real.exp t)
    let W := fun t ↦ J t - Real.exp t + c * t
    let P := fun t ↦ F t + (Chebyshev.psi (Real.exp t) - Real.exp t + c) * f t - W t * g t
    (∑ n ∈ Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊,
        ArithmeticFunction.vonMangoldt n * f (Real.log n)) =
      P b - P a + ∫ t in a..b, W t * h t := by
  intro J W P
  have hj : ContinuousOn J (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact AnalyticNumberTheory.Arithmetic.continuousOn_logWeighted_exp a b
  have hc : Continuous (fun t ↦ (Real.exp t - c * t) * h t) :=
    (Real.continuous_exp.sub (continuous_const.mul continuous_id)).mul hh
  have hi :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ smooth_primitive hf hg hF c t)
      (hc.intervalIntegrable a b)
  have he :
    (∫ t in a..b, W t * h t) =
      (∫ t in a..b, J t * h t) - ∫ t in a..b, (Real.exp t - c * t) * h t := by
    rw [←
      intervalIntegral.integral_sub (f := fun t ↦ J t * h t)
        (hj.mul hh.continuousOn).intervalIntegrable (hc.intervalIntegrable a b)]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [W]
    ring
  rw [AnalyticNumberTheory.Arithmetic.logWeighted_double_sum hab hf hg hh, he, hi]
  dsimp only [P, W, J]
  ring

/-- An exponential times a differentiable function has the expected
product derivative. This form avoids dividing by exponentials during
the two differentiations of an affine weight. -/
private theorem exp_weight_deriv {v : ℝ → ℝ} {m : ℝ} (hv : ∀ t, HasDerivAt v m t) (s t : ℝ) :
    HasDerivAt (fun u ↦ Real.exp (s * u) * v u) (Real.exp (s * t) * (s * v t + m)) t := by
  have h := (((hasDerivAt_id' t).const_mul s).exp.mul (hv t))
  convert h using 1
  ring

/-- On an affine cell, the first derivative of the weight has coefficient
2m-v. The second derivative supplies the integrated error coefficient. -/
private theorem affine_derivs {v : ℝ → ℝ} {m : ℝ} (hv : ∀ t, HasDerivAt v m t) :
    let f := fun t ↦ Real.exp (-t / 2) * (2 * v t)
    let g := fun t ↦ Real.exp (-t / 2) * (2 * m - v t)
    let h := fun t ↦ Real.exp (-t / 2) * (-m - (2 * m - v t) / 2)
    (∀ t, HasDerivAt f (g t) t) ∧ (∀ t, HasDerivAt g (h t) t) ∧ Continuous h := by
  intro f g h
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have hd := exp_weight_deriv (fun u ↦ (hv u).const_mul 2) (-1 / 2) t
    simp only [show ∀ x : ℝ, -1 / 2 * x = -x / 2 from fun x ↦ by ring] at hd
    unfold f g
    convert hd using 1
    ring
  · intro t
    have hd := exp_weight_deriv (fun u ↦ (hv u).const_sub (2 * m)) (-1 / 2) t
    simp only [show ∀ x : ℝ, -1 / 2 * x = -x / 2 from fun x ↦ by ring] at hd
    unfold g h
    convert hd using 1
    ring
  have hc : Continuous v := continuous_iff_continuousAt.mpr fun u ↦ (hv u).continuousAt
  unfold h
  fun_prop

/-- The primitive for the expected density has a closed endpoint expression
on every affine piece. The derivative equals exp(t) times the original weight. -/
private theorem cellMain_deriv {v : ℝ → ℝ} {m : ℝ} (hv : ∀ t, HasDerivAt v m t) (t : ℝ) :
    HasDerivAt (fun u ↦ cellMain m u (v u)) (Real.exp t * (Real.exp (-t / 2) * (2 * v t))) t := by
  have hd := (exp_weight_deriv (fun u ↦ (hv u).sub_const (2 * m)) (1 / 2) t).const_mul 4
  simp only [one_div, inv_mul_eq_div] at hd
  have he : Real.exp t * Real.exp (-t / 2) = Real.exp (t / 2) := by
    rw [← Real.exp_add, show t + -t / 2 = t / 2 by ring]
  unfold cellMain
  simp only [← mul_assoc] at hd
  rw [← mul_assoc, he]
  convert hd using 1
  ring

/-- The exponential multiplier in log coordinates is the reciprocal square
root at each positive integer. No value at the excluded index zero is used. -/
private theorem logCellMass_eq (v : ℝ → ℝ) (a b : ℝ) :
    logCellMass v a b =
      ∑ n ∈ Finset.Ioc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊,
        ArithmeticFunction.vonMangoldt n * (Real.exp (-Real.log n / 2) * (2 * v (Real.log n))) := by
  apply Finset.sum_congr rfl
  intro n hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hn).1)
  rw [neg_div, Real.exp_neg, Real.exp_half, Real.exp_log hp, div_eq_mul_inv]
  ring

/-- Double partial summation on a single affine cell. The two boundary
corrections retain the exact shifted psi and integrated errors. Only the
last integral needs an absolute bound, so interior endpoints can cancel
before any estimate is made. -/
theorem logCellMass_affine {a b : ℝ} (hab : a ≤ b) (c : ℝ) {v : ℝ → ℝ} {m : ℝ}
    (hv : ∀ t, HasDerivAt v m t) :
    logCellMass v a b =
      cellMain m b (v b) - cellMain m a (v a) +
        (cellCorrection c m b (v b) - cellCorrection c m a (v a)) +
        ∫ t in a..b, integratedPsiError c t * (-m - (2 * m - v t) / 2) := by
  obtain ⟨hf, hg, hh⟩ := affine_derivs hv
  rw [logCellMass_eq, shifted_double_sum hab c hf hg hh (cellMain_deriv hv)]
  dsimp only
  apply congrArg₂ (· + ·)
  · unfold cellCorrection shiftedPsiError integratedPsiError
    simp only [neg_div, Real.exp_neg]
    simp only [div_eq_mul_inv]
    ring
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [integratedPsiError]
  rw [neg_div, Real.exp_neg, div_eq_mul_inv _ (Real.exp (t / 2)), mul_assoc]

end PseudoPrime.PrimeTestBounds.MillerRabin
