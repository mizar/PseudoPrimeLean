/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleScalar
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixPrimePower
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeSum
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeSum
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleScalar
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleScalarShape
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixMiddleGamma
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddlePrimeUpper
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedFourierBudgetCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedWeightedSplineHeights
import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevPsiLeeNosal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The lower signed prime-power bound above the reflected Fourier cutoff -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Beyond logarithmic cutoff 53, the prime cutoff exceeds the domain threshold
for the Lee–Nosal bound on `ψ`. -/
private theorem prime_cutoff_ge_101 {X : ℝ} (hX : 0 < X) (hS : 53 ≤ Real.log X) : 101 ≤ X := by
  calc
    _ ≤ (2 : ℝ) ^ 7 := by norm_num only
    _ ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num only) Real.exp_one_gt_two.le 7
    _ = Real.exp ((7 : ℕ) * (1 : ℝ)) := (Real.exp_natCast_mul 7 1).symm
    _ ≤ Real.exp (Real.log X) :=
      Real.exp_le_exp.mpr
        (by
          norm_num only [Nat.cast_ofNat, mul_one]
          exact (by norm_num only : (7 : ℝ) ≤ 53).trans hS)
    _ = _ := Real.exp_log hX

/-- Under RH the envelope error absorbs the Chebyshev jump for every `X ≥ 101`.
The jump bound and the error in the continuous formula are supplied separately. -/
private theorem refined_envelope_absorb_jump (hRH : RiemannHypothesis) {X J P j : ℝ} (hX : 101 ≤ X)
    (hj₀ : 0 ≤ j) (hj : j ≤ 1.371)
    (hP :
      J * Real.sqrt X + j * ((Chebyshev.psi X - X) / Real.sqrt X) -
          (0.38 + 156 * Real.exp (-Real.log X / 2)) ≤
        P) :
    J * Real.sqrt X - refinedMidEnvelopeError (Real.log X) ≤ P := by
  let S := Real.log X
  let E := S * (S - Real.log S) / (8 * Real.pi)
  have habs : |Chebyshev.psi X - X| / Real.sqrt X ≤ E :=
    AnalyticNumberTheory.Arithmetic.psi_lee_nosal_of_RH hRH hX
  have hE := (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)).trans habs
  have hneg : -E ≤ (Chebyshev.psi X - X) / Real.sqrt X := by
    have h := div_le_div_of_nonneg_right (neg_abs_le (Chebyshev.psi X - X)) (Real.sqrt_nonneg X)
    rw [neg_div] at h
    exact (neg_le_neg habs).trans h
  have hjump := mul_le_mul_of_nonneg_left hneg hj₀
  have hscale := mul_le_mul_of_nonneg_right hj hE
  rw [mul_neg] at hjump
  unfold refinedMidEnvelopeError
  rw [show refinedMidScalarA * (Real.log X * (Real.log X - Real.log (Real.log X))) = 1.371 * E by
      unfold refinedMidScalarA; dsimp only [E, S]; ring]
  linarith only [hP, hjump, hscale]

/-- Transfer a lower bound for the continuous Appendix A prime-power sum
to the signed sum for a uniform Korselt triple. The RH estimate for the
Chebyshev jump applies from `X = 101`. -/
private theorem refined_prime_lower_of_zeta {n p q r : ℕ}
    [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hRH : RiemannHypothesis) (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ} (hX : 101 ≤ X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hlow : (refinedAppendixMass - refinedAppendixJump) * Real.sqrt X -
        (0.38 + 156 * Real.exp (-Real.log X / 2)) ≤
      ∑' m : ℕ, (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
        refinedAppendixZetaTest (Real.log X) (Real.log m)) :
    refinedAppendixMass * Real.sqrt X - refinedMidEnvelopeError (Real.log X) ≤
      refinedMidPrimeSum hp hq hr X := by
  obtain ⟨hj₀, hj⟩ := refined_appendix_jump_bounds refined_boundary_controls_certified
  apply refined_envelope_absorb_jump hRH hX hj₀.le hj.le
  have hX₀ : 0 < X := (by norm_num only : (0 : ℝ) < 101).trans_le hX
  have hsigned := refined_appendix_sum_le_signed hn ho hu hprod hp hq hr hX₀ hpass
  rw [refined_appendix_sum_split_zeta hX₀, mul_div_assoc] at hsigned
  have hroot : X / Real.sqrt X = Real.sqrt X := by
    apply (div_eq_iff (Real.sqrt_pos.mpr hX₀).ne').mpr
    exact (Real.mul_self_sqrt hX₀.le).symm
  rw [sub_div, mul_sub, hroot]
  unfold refinedMidPrimeSum
  linarith only [hlow, hsigned]

/-- For a uniform Korselt triple passing all prime bases up to `X`, the certified reflected
Fourier and arithmetic estimates give the signed prime-sum lower bound on `log X ≥ 53`. -/
theorem refined_prime_lower_log53 {n p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hRH : RiemannHypothesis) (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ} (hX : 0 < X)
    (hS : 53 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n)) :
    refinedAppendixMass * Real.sqrt X - refinedMidEnvelopeError (Real.log X) ≤
      refinedMidPrimeSum hp hq hr X := by
  have hcontrols := refined_boundary_controls_certified
  exact refined_prime_lower_of_zeta hRH hn ho hu hprod hp hq hr (prime_cutoff_ge_101 hX hS) hpass
    (refined_zeta_prime_power_lower hRH hX hS hcontrols
      (refined_remainder_certified_of_boundary hcontrols) (refined_angular_fourier_certified hS))

/-- Under RH and the all-pass hypothesis for a uniform Korselt triple,
the reflected Fourier budget and weighted remainder estimates imply the
signed prime-sum lower bound at any `X ≥ 101`. -/
theorem refined_prime_lower_of_weighted_bounds {n p q r : ℕ}
    [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hRH : RiemannHypothesis) (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {X M K : ℝ}
    (hX : 101 ≤ X) (hK : 0 ≤ K) (hE : 2 * M + K / 2 ≤ 156)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hsize : ∀ u ≥ Real.log X, |refinedAppendixRemainder u| ≤ M * Real.exp (-u / 2))
    (hdiff : ∀ y > 0, |refinedAppendixRemainder (Real.log X) -
      refinedAppendixRemainder (Real.log X - y)| ≤
      2 * K * Real.exp (-Real.log X / 2) * (Real.exp (y / 2) - 1))
    (hF : ∀ t : ℝ, ‖splineAngularFourier (refinedAppendixZetaTest (Real.log X)) t‖ ≤
      (3800 / 231) / (1 / 4 + t ^ 2)) :
    refinedAppendixMass * Real.sqrt X - refinedMidEnvelopeError (Real.log X) ≤
      refinedMidPrimeSum hp hq hr X := by
  apply refined_prime_lower_of_zeta hRH hn ho hu hprod hp hq hr hX hpass
  have hX₀ : 0 < X := (by norm_num only : (0 : ℝ) < 101).trans_le hX
  have hlow := refined_zeta_lower_of_weighted_bounds hRH hX₀ hK hsize hdiff hF
  have he := mul_le_mul_of_nonneg_right hE (Real.exp_nonneg (-Real.log X / 2))
  linarith only [hlow, he]

/-- Above 28.251, the short overlap of the translated spline gives a
weighted Appendix A remainder height of 58. -/
private theorem refined_remainder_height_edge {u : ℝ} (hu : 28.251 ≤ u) :
    |refinedAppendixRemainder u| ≤ 58 * Real.exp (-u / 2) := by
  let e : ℝ := 155 / 10 ^ 8
  have h₀ : 0 ≤ u := (by norm_num only : (0 : ℝ) ≤ 28.251).trans hu
  have hK := refined_mid_weighted_kernel_edge hu
  change |refinedSplineTranslatedKernel e u| * Real.exp ((u - e) / 2) ≤
    2.56 * max (50 + e - u) 0 at hK
  have hD : max (50 + e - u) 0 ≤ 22 :=
    max_le (by dsimp only [e]; linarith only [hu]) (by norm_num only)
  have he : Real.exp (e / 2) ≤ 1.001 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num only [e])
      (by norm_num only [e])).trans (by norm_num only [e])
  have hKw : |refinedSplineTranslatedKernel e u| * Real.exp (u / 2) ≤ 2.56 * 22 * 1.001 := by
    rw [show u / 2 = (u - e) / 2 + e / 2 by ring, Real.exp_add, ← mul_assoc]
    exact mul_le_mul (hK.trans (mul_le_mul_of_nonneg_left hD (by norm_num only)))
      he (Real.exp_nonneg _) (by norm_num only)
  obtain ⟨hj₀, hj⟩ := refined_appendix_jump_bounds refined_boundary_controls_certified
  rw [refinedAppendixRemainder, ite_eq_left h₀, refinedAppendixEnvelope,
    refined_spline_clip_kernel_eq h₀]
  have h := mul_le_mul_of_nonneg_right
    (abs_sub (refinedSplineTranslatedKernel e u) (refinedAppendixJump * Real.exp (-u / 2)))
    (Real.exp_nonneg (u / 2))
  rw [add_mul, abs_mul (a := refinedAppendixJump), abs_of_nonneg hj₀.le,
    abs_of_nonneg (Real.exp_nonneg _), mul_assoc refinedAppendixJump, ← Real.exp_add,
    show -u / 2 + u / 2 = 0 by ring, Real.exp_zero, mul_one] at h
  have hB : |refinedSplineTranslatedKernel e u - refinedAppendixJump * Real.exp (-u / 2)| *
      Real.exp (u / 2) ≤ 58 := h.trans (by linarith only [hKw, hj])
  refine ((le_div_iff₀ (Real.exp_pos (u / 2))).mpr hB).trans_eq ?_
  rw [neg_div, Real.exp_neg, div_eq_mul_inv]

/-- From cutoff 28.251 the signed prime-sum lower bound follows from the
reflected Fourier bound and a weighted difference bound with constant 80.
The existing spline overlap estimate supplies the weighted height. -/
theorem refined_prime_lower_of_edge_bounds {n p q r : ℕ}
    [NeZero p] [NeZero q] [NeZero r] [NeZero n]
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact (2 < p)] [Fact (2 < q)] [Fact (2 < r)]
    (hRH : RiemannHypothesis) (hn : 1 < n) (ho : Odd n) (hu : UniformKorseltTriple n)
    (hprod : n = p * q * r) (hp : Odd p) (hq : Odd q) (hr : Odd r) {X : ℝ}
    (hX : 101 ≤ X) (hS : 28.251 ≤ Real.log X)
    (hpass : ∀ l : ℕ, l.Prime → (l : ℝ) ≤ X → PrimeTest.StrongMillerRabinPass n (l : ZMod n))
    (hdiff : ∀ y > 0, |refinedAppendixRemainder (Real.log X) -
      refinedAppendixRemainder (Real.log X - y)| ≤
      160 * Real.exp (-Real.log X / 2) * (Real.exp (y / 2) - 1))
    (hF : ∀ t : ℝ, ‖splineAngularFourier (refinedAppendixZetaTest (Real.log X)) t‖ ≤
      (3800 / 231) / (1 / 4 + t ^ 2)) :
    refinedAppendixMass * Real.sqrt X - refinedMidEnvelopeError (Real.log X) ≤
      refinedMidPrimeSum hp hq hr X := by
  refine refined_prime_lower_of_weighted_bounds (M := 58) (K := 80)
    hRH hn ho hu hprod hp hq hr hX (by norm_num only) (by norm_num only) hpass
    (fun _ h ↦ refined_remainder_height_edge (hS.trans h)) ?_ hF
  simpa only [show (2 : ℝ) * 80 = 160 by norm_num only] using hdiff

end PseudoPrime.PrimeTestBounds.MillerRabin
