/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.ExponentialTaylorCertificates

/-! # Positive exponential Taylor sums and endpoint transport -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The first n nonnegative exponential Taylor terms at rational height t.
For t at least zero the sum is a lower bound for exp(t). The rational value
is used to evaluate reserved prime-power rows at later rational scales. -/
def gammaPositiveTaylor (t : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, t ^ i / (i.factorial : ℚ)

/-- Input: a nonnegative rational height and any term count.
Claim: the cast Taylor polynomial is at most the actual exponential.
Proof: cast the sum and use Real.sum_le_exp_of_nonneg.
This transfers the exact polynomial used in reserved rows to the real bound. -/
theorem gamma_positive_taylor_le_exp {t : ℚ} (ht : 0 ≤ t) (n : ℕ) :
    (gammaPositiveTaylor t n : ℝ) ≤ Real.exp (t : ℝ) := by
  simpa only [gammaPositiveTaylor, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast] using
    Real.sum_le_exp_of_nonneg ((Rat.cast_nonneg (K := ℝ)).mpr ht) n

end PseudoPrime.Analysis
