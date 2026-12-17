/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1539
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1540
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1541
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1542
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1543
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1544
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1545
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1546
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1547
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1549
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1550
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1551
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1554
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1557
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1559
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1563
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1568
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1573
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1578
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1583
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1588
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1593
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1598
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArc1603

/-! # Upper moving interval of the corrected criterion -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The second continuous range follows by joining the certified
closed comparisons at their exact rational endpoints. -/
theorem fixedShort_arc_upper (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 4264.6881 6023.822 := by
  have h := arc_1539 hrh
  have h := h.join (arc_1540_through_1541 hrh)
  have h := h.join (arc_1541_through_1542 hrh)
  have h := h.join (arc_1542_through_1543 hrh)
  have h := h.join (arc_1543_through_1544 hrh)
  have h := h.join (arc_1544_through_1545 hrh)
  have h := h.join (arc_1545_through_1546 hrh)
  have h := h.join (arc_1546_through_1547 hrh)
  have h := h.join (arc_1547_through_1549 hrh)
  have h := h.join (arc_1549_through_1550 hrh)
  have h := h.join (arc_1550_through_1551 hrh)
  have h := h.join (arc_1551_through_1554 hrh)
  have h := h.join (arc_1554_through_1557 hrh)
  have h := h.join (arc_1557_through_1559 hrh)
  have h := h.join (arc_1559_through_1563 hrh)
  have h := h.join (arc_1563_through_1568 hrh)
  have h := h.join (arc_1568_through_1573 hrh)
  have h := h.join (arc_1573_through_1578 hrh)
  have h := h.join (arc_1578_through_1583 hrh)
  have h := h.join (arc_1583_through_1588 hrh)
  have h := h.join (arc_1588_through_1593 hrh)
  have h := h.join (arc_1593_through_1598 hrh)
  have h := h.join (arc_1598_through_1603 hrh)
  have h := h.join (arc_1603_through_1609 hrh)
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
