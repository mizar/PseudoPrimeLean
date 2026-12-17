/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowerBlock
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow00
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow01
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow02
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow00
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow01
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow02

/-! # Power credits through 3179089 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point2879809 : PowerPoint 2879809 1487 (350577123 / 10000000000) := by
  exact
    power_point 1697 2 2879809 1487 11 22 (350577123 / 10000000000) (185915431 / 25000000)
      (1697000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2886601 : PowerPoint 2886601 1487 (175109949 / 5000000000) := by
  exact
    power_point 1699 2 2886601 1487 11 22 (175109949 / 5000000000) (74377951 / 10000000)
      (1699000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2920681 : PowerPoint 2920681 1488 (348445343 / 10000000000) := by
  exact
    power_point 1709 2 2920681 1488 11 22 (348445343 / 10000000000) (372183183 / 50000000)
      (1709000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2961841 : PowerPoint 2961841 1490 (346341 / 10000000) := by
  exact
    power_point 1721 2 2961841 1490 11 22 (346341 / 10000000) (745066077 / 100000000)
      (1721000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2968729 : PowerPoint 2968729 1490 (69198581 / 2000000000) := by
  exact
    power_point 1723 2 2968729 1490 11 22 (69198581 / 2000000000) (745182221 / 100000000)
      (1723000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3003289 : PowerPoint 3003289 1491 (172131777 / 5000000000) := by
  exact
    power_point 1733 2 3003289 1491 11 22 (172131777 / 5000000000) (372880463 / 50000000)
      (1733000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3031081 : PowerPoint 3031081 1492 (13715731 / 400000000) := by
  exact
    power_point 1741 2 3031081 1492 11 22 (13715731 / 400000000) (746221491 / 100000000)
      (1741000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3052009 : PowerPoint 3052009 1493 (341873167 / 10000000000) := by
  exact
    power_point 1747 2 3052009 1493 11 22 (341873167 / 10000000000) (746565529 / 100000000)
      (1747000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3073009 : PowerPoint 3073009 1493 (170429751 / 5000000000) := by
  exact
    power_point 1753 2 3073009 1493 11 22 (170429751 / 5000000000) (373454193 / 50000000)
      (1753000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3094081 : PowerPoint 3094081 1494 (339852221 / 10000000000) := by
  exact
    power_point 1759 2 3094081 1494 11 22 (339852221 / 10000000000) (93406259 / 12500000)
      (1759000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3157729 : PowerPoint 3157729 1496 (16843403 / 500000000) := by
  exact
    power_point 1777 2 3157729 1496 11 22 (16843403 / 500000000) (37413409 / 5000000)
      (1777000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3179089 : PowerPoint 3179089 1497 (167942851 / 5000000000) := by
  exact
    power_point 1783 2 3179089 1497 11 22 (167942851 / 5000000000) (748605259 / 100000000)
      (1783000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- On row 0, collect the positive credits for powers above 2866249
through 3179089. Both endpoint lags are checked at every step. -/
theorem power_0_3179089 :
    PowerBlock midRow0 2866249 3179089 (178588877050943 / 50000000000000000000) := by
  have h := PowerBlock.start midRow0 2866249
  have h :=
    h.step
      (point2879809.credit mid_row_0_valid (by decide +kernel) (130989 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (45921746764647 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2886601.credit mid_row_0_valid (by decide +kernel) (130989 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (91796700983769 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2920681.credit mid_row_0_valid (by decide +kernel) (29911 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (133486095601661 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2961841.credit mid_row_0_valid (by decide +kernel) (49149 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (167530723219661 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2968729.credit mid_row_0_valid (by decide +kernel) (49149 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (201541133795351 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3003289.credit mid_row_0_valid (by decide +kernel) (44181 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (231960949953899 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3031081.credit mid_row_0_valid (by decide +kernel) (9869 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (259033059801699 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3052009.credit mid_row_0_valid (by decide +kernel) (14017 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (141496620355447 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3073009.credit mid_row_0_valid (by decide +kernel) (14017 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (76720594727141 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3094081.credit mid_row_0_valid (by decide +kernel) (3861 / 625000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (16393854485653 / 5000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3157729.credit mid_row_0_valid (by decide +kernel) (23427 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3436607057963 / 1000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3179089.credit mid_row_0_valid (by decide +kernel) (40243 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (178588877050943 / 50000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 1, collect the positive credits for powers above 2866249
through 3179089. Both endpoint lags are checked at every step. -/
theorem power_1_3179089 :
    PowerBlock midRow1 2866249 3179089 (52931584501341 / 6250000000000000000) := by
  have h := PowerBlock.start midRow1 2866249
  have h :=
    h.step
      (point2879809.credit mid_row_1_valid (by decide +kernel) (261093 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (91533232775439 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2886601.credit mid_row_1_valid (by decide +kernel) (261093 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (182973196603953 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2920681.credit mid_row_1_valid (by decide +kernel) (7781 / 312500000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (269733299448209 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2961841.credit mid_row_1_valid (by decide +kernel) (223929 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (347289093237209 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2968729.credit mid_row_1_valid (by decide +kernel) (223929 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (212383469230477 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3003289.credit mid_row_1_valid (by decide +kernel) (6599 / 312500000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (248732192316013 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3031081.credit mid_row_1_valid (by decide +kernel) (99187 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (141371373791719 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3052009.credit mid_row_1_valid (by decide +kernel) (18563 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (314473705578543 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3073009.credit mid_row_1_valid (by decide +kernel) (18563 / 1000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (346110580256673 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3094081.credit mid_row_1_valid (by decide +kernel) (86507 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2346938602117 / 312500000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3157729.credit mid_row_1_valid (by decide +kernel) (148437 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (40051201844983 / 5000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3179089.credit mid_row_1_valid (by decide +kernel) (68299 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (52931584501341 / 6250000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 2, collect the positive credits for powers above 2866249
through 3179089. Both endpoint lags are checked at every step. -/
theorem power_2_3179089 :
    PowerBlock midRow2 2866249 3179089 (83827862459961 / 6250000000000000000) := by
  have h := PowerBlock.start midRow2 2866249
  have h :=
    h.step
      (point2879809.credit mid_row_2_valid (by decide +kernel) (88589 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (31057276749447 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2886601.credit mid_row_2_valid (by decide +kernel) (88589 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (62082907293369 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2920681.credit mid_row_2_valid (by decide +kernel) (87871 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (46350574014061 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2961841.credit mid_row_2_valid (by decide +kernel) (68251 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (15281099689609 / 3125000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2968729.credit mid_row_2_valid (by decide +kernel) (68251 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (607066998863263 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3003289.credit mid_row_2_valid (by decide +kernel) (4177 / 125000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (722106108067903 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3031081.credit mid_row_2_valid (by decide +kernel) (162959 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (833861198469353 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3052009.credit mid_row_2_valid (by decide +kernel) (158329 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (942118071785239 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3073009.credit mid_row_2_valid (by decide +kernel) (158329 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (210010791993911 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3094081.credit mid_row_2_valid (by decide +kernel) (306507 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (577110522335801 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3157729.credit mid_row_2_valid (by decide +kernel) (284033 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (624951345178791 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3179089.credit mid_row_2_valid (by decide +kernel) (271947 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (83827862459961 / 6250000000000000000) (by decide +kernel)
  exact h.extend (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
