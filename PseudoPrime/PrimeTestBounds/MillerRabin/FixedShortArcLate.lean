/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1666
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1667
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1675
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1685
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1696
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1705
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1715
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1725

/-! # Late moving interval of the corrected criterion -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The last continuous range follows by joining the certified
closed comparisons at their exact rational endpoints. -/
theorem fixedShort_arc_late (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 7999.435 11003.2907 := by
  have h := arc_1666 hrh
  have h := h.join (arc_1667_through_1675 hrh)
  have h := h.join (arc_1675_through_1685 hrh)
  have h := h.join (arc_1685_through_1696 hrh)
  have h := h.join (arc_1696_through_1705 hrh)
  have h := h.join (arc_1705_through_1715 hrh)
  have h := h.join (arc_1715_through_1725 hrh)
  have h := h.join (arc_1725_through_1730 hrh)
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
