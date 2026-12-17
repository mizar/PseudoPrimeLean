/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTicks
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.WeightedPsi

/-! # Interval certificates for corrected fixed boundaries -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A lower tick for psi at m in the units of the joint logarithm grid.
Only the two endpoint scalars are needed to link consecutive blocks. -/
def PsiTick (m A : ℕ) : Prop :=
  (A : ℝ) ≤ AnalyticNumberTheory.JointChebyshev.scale * Chebyshev.psi m

/-- The weighted sieve computes the prime contribution to a step ending at b.
Start at the next even integer to include all odd primes, and use the lower
logarithm tick of that starting point. -/
def primeStepTick (a b : ℕ) : ℕ :=
  let l := a + a % 2
  AnalyticNumberTheory.ThetaLeeNosal.weightedThetaTick l b AnalyticNumberTheory.JointChebyshev.scale
    (AnalyticNumberTheory.JointChebyshev.primeTicks AnalyticNumberTheory.JointChebyshev.gridTicks
        (AnalyticNumberTheory.JointChebyshev.gridTicks 32) l).1

/-- Combine a checked sieve tick with a separate increment for higher powers.
The integer inequalities certify the sieve range and the outgoing psi tick. -/
theorem PsiTick.step {a A : ℕ} (h : PsiTick a A) (b B k d : ℕ)
    (hd : AnalyticNumberTheory.JointChebyshev.PowerTick a b d)
    (hc :
      1 ≤ a + a % 2 ∧ a + a % 2 ≤ b ∧ b + 1 < 4097 * 4097 ∧ primeStepTick a b = k ∧ B ≤ A + k + d) :
    PsiTick b B := by
  exact
    AnalyticNumberTheory.JointChebyshev.psi_weighted_step h (a + a % 2) k d hc.1
      (Nat.le_add_right _ _) hc.2.1 hc.2.2.1 hc.2.2.2.1 hd hc.2.2.2.2

/-- A uniform corrected psi lower bound on the closed unit interval above m.
The signed parameter z gives a lower bound of minus z thousandths, including
the log(2π) correction in the numerator. -/
def CorrectedBoundary (m : ℕ) (z : ℤ) : Prop :=
  ∀ x : ℝ,
    (m : ℝ) ≤ x →
      x ≤ (m : ℝ) + 1 →
      -(z : ℝ) / 1000 ≤ (Chebyshev.psi x - x + Real.log (2 * Real.pi)) / Real.sqrt x

/-- A lower psi tick plus a signed root comparison controls the full interval.
The positive left endpoint justifies division by the square root. -/
theorem PsiTick.boundary {m A : ℕ} (h : PsiTick m A) (r : ℕ) {z : ℤ} (hm : 0 < m)
    (hc : correctedTickCheck m A r z) : CorrectedBoundary m z := by
  intro x hl hu
  apply hc.sound _ ((Nat.cast_pos.mpr hm).trans_le hl) hl hu
  simpa only [PsiTick, AnalyticNumberTheory.JointChebyshev.scale, Nat.cast_pow,
    Nat.cast_ofNat] using h

/-- The million endpoint of the joint sieve initializes the weighted walk.
The grid has scale ten to the twelfth. -/
theorem psiTick_million : PsiTick 1000000 999586518104918955 := by
  simpa only [PsiTick, AnalyticNumberTheory.JointChebyshev.scale, Nat.cast_pow,
    Nat.cast_ofNat] using fixedShort_million_tick

end PseudoPrime.PrimeTestBounds.MillerRabin
