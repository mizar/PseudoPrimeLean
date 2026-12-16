/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.Band3500
public import PseudoPrime.AnalyticNumberTheory.JointChebyshev.HighBatch3500
import PseudoPrime.AnalyticNumberTheory.JointChebyshev.JointSharpReplay

/-! # First high prefix -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.JointChebyshev

/-- The batch starting at 3500 gives the 179/250 psi estimate on [3500, 6539)
and the exit state used by the short Miller–Rabin prefixes. -/
theorem first_sharp_prefix :
    Valid ⟨6539, 6525660194961613, 6525735033785668, 99186924014031, 99187319472619⟩ ∧
      ∀ x : ℝ, 3500 ≤ x → x < 6539 → sharpEstimate 1931 x := by
  exact sharpBatch3500 prefix3500.1

/-- The first high batch extends both square-root estimates from the 3500 prefix. -/
theorem first_high_prefix :
    Valid ⟨6539, 6525660194961613, 6525735033785668, 99186924014031, 99187319472619⟩ ∧
      ∀ x : ℝ, 3500 ≤ x → x < 6539 → highEstimate x := by
  exact sharp_to_high (sharp_weaken (v := 1931) (by decide) (by decide) sharpBatch3500)
    prefix3500.1

end PseudoPrime.AnalyticNumberTheory.JointChebyshev
