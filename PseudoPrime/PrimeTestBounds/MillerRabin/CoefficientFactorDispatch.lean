/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientBoundOn
public import PseudoPrime.PrimeTestBounds.MillerRabin.CompositeFactorPartition

/-! # Combine five certified factor-class bounds at an arbitrary coefficient -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Combine the five factor-pattern bounds for the same coefficient and interval.
The factor partition chooses one available certificate for each odd composite. -/
theorem BoundOn.all_types {c a b : ℚ}
    (semi : BoundOn SemiFactors c a b) (square : BoundOn SquareFactor c a b)
    (four : BoundOn FourFactors c a b) (three : BoundOn ThreeNonUKT c a b)
    (uniform : BoundOn UniformKorseltTriple c a b) : BoundOn (fun _ ↦ True) c a b := by
  intro n hn ho hc _ hg hlo hhi
  rcases composite_factor_cases hn hc with hs | hs | hf | ht | hu
  · exact semi n hn ho hc hs hg hlo hhi
  · exact square n hn ho hc hs hg hlo hhi
  · exact four n hn ho hc hf hg hlo hhi
  · exact three n hn ho hc ht hg hlo hhi
  · exact uniform n hn ho hc hu hg hlo hhi

end PseudoPrime.PrimeTestBounds.MillerRabin
