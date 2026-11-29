/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorWidthCaps
public import PseudoPrime.PrimeTestBounds.MillerRabin.InteriorWidthWitness

/-! # Witness routing for the width-five cells -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For the width-five kernel a radius log at most four suffices for
the support and Gamma conditions. A positive gap at `r = s * log n`
then gives a rejecting prime within any coefficient at least `s ^ 2`. -/
public theorem exists_reject_width5_cell {n J : ℕ} [NeZero n] (hn : 1 < n) (ho : Odd n) (hJ : 1 ≤ J)
    (hi : J ≤ (PrimeTest.fermatSubgroup n).index)
    (hg : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {s c r : ℝ} (hs : s ≠ 0)
    (hc : s ^ 2 ≤ c) (hrEq : r = s * Real.log n) (hr : 1 ≤ r) (hX : 17 ≤ r ^ 2)
    (hlog : Real.log r ≤ 4)
    (hpsi : ∀ t ∈ Set.Icc (17 : ℝ) (r ^ 2), t - (81 / 100 : ℝ) * Real.sqrt t ≤ Chebyshev.psi t)
    (hgap : 0 < interiorWidthGap 5 (81 / 100) s (J : ℝ) 594 1902 r) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) ≤ c * (Real.log n) ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  exact
    exists_reject_width_cell hn ho hJ hi hg (by norm_num only) (by norm_num only)
      interior_width5_caps.1 interior_width5_caps.2 hs hc hrEq hr hX (by linarith only [hlog])
      (by linarith only [hlog]) hpsi hgap

end PseudoPrime.PrimeTestBounds.MillerRabin
