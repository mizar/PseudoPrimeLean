/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleScalar
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixPrimePower
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleScalar
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedMiddleScalarShape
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

/-- The signed prime-power sum of the three pair characters at cutoff `X`, evaluated
over the support of the fixed translated kernel. -/
noncomputable def refinedMidPrimeSum {p q r : ℕ} (hp : Odd p) (hq : Odd q) (hr : Odd r) (X : ℝ) :
    ℝ :=
  ∑ m ∈ Finset.Ioc 0 ⌊Real.exp (Real.log X + 13 / 2 - 155 / 10 ^ 8)⌋₊,
    (ArithmeticFunction.vonMangoldt m / Real.sqrt m) *
      (splinePairTrace hp hq hr m *
        refinedSplineTranslatedKernel (155 / 10 ^ 8) (Real.log X - Real.log m))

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
  obtain ⟨hj₀, hj⟩ := refined_appendix_jump_bounds hcontrols
  apply refined_envelope_absorb_jump hRH (prime_cutoff_ge_101 hX hS) hj₀.le hj.le
  have hlow :=
    refined_zeta_prime_power_lower hRH hX hS hcontrols
      (refined_remainder_certified_of_boundary hcontrols) (refined_angular_fourier_certified hS)
  have hsigned := refined_appendix_sum_le_signed hn ho hu hprod hp hq hr hX hpass
  rw [refined_appendix_sum_split_zeta hX, mul_div_assoc] at hsigned
  have hroot : X / Real.sqrt X = Real.sqrt X := by
    apply (div_eq_iff (Real.sqrt_pos.mpr hX).ne').mpr
    exact (Real.mul_self_sqrt hX.le).symm
  rw [sub_div, mul_sub, hroot]
  unfold refinedMidPrimeSum
  linarith only [hlow, hsigned]

end PseudoPrime.PrimeTestBounds.MillerRabin
