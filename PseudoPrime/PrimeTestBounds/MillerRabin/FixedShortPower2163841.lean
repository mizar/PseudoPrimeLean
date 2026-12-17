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

/-! # Power credits through 2163841 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point2024929 : PowerPoint 2024929 1452 (40818117 / 1000000000) := by
  exact
    power_point 1423 2 2024929 1452 11 21 (40818117 / 1000000000) (726052257 / 100000000)
      (1423000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2036329 : PowerPoint 2036329 1452 (40719437 / 1000000000) := by
  exact
    power_point 1427 2 2036329 1452 11 21 (40719437 / 1000000000) (726332959 / 100000000)
      (1427000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2042041 : PowerPoint 2042041 1452 (406702877 / 10000000000) := by
  exact
    power_point 1429 2 2042041 1452 11 21 (406702877 / 10000000000) (145294603 / 20000000)
      (1429000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2048383 : PowerPoint 2048383 1453 (270772971 / 10000000000) := by
  exact
    power_point 127 3 2048383 1453 7 21 (270772971 / 10000000000) (242209353 / 50000000)
      (286243463 / 200000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2053489 : PowerPoint 2053489 1453 (202861839 / 5000000000) := by
  exact
    power_point 1433 2 2053489 1453 11 21 (202861839 / 5000000000) (36337627 / 5000000)
      (1433000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2070721 : PowerPoint 2070721 1454 (101066069 / 2500000000) := by
  exact
    power_point 1439 2 2070721 1454 11 21 (101066069 / 2500000000) (11362037 / 1562500)
      (1439000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2093809 : PowerPoint 2093809 1455 (402335739 / 10000000000) := by
  exact
    power_point 1447 2 2093809 1455 11 21 (402335739 / 10000000000) (72772477 / 10000000)
      (1447000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2097152 : PowerPoint 2097152 1455 (9572833 / 2500000000) := by
  exact
    power_point 2 21 2097152 1455 1 21 (9572833 / 2500000000) (17328679 / 25000000)
      (22627417 / 15625) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2105401 : PowerPoint 2105401 1456 (401378813 / 10000000000) := by
  exact
    power_point 1451 2 2105401 1456 11 21 (401378813 / 10000000000) (728000823 / 100000000)
      (1451000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2111209 : PowerPoint 2111209 1456 (50112771 / 1250000000) := by
  exact
    power_point 1453 2 2111209 1456 11 21 (50112771 / 1250000000) (182034641 / 25000000)
      (1453000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2128681 : PowerPoint 2128681 1457 (99869863 / 2500000000) := by
  exact
    power_point 1459 2 2128681 1457 11 21 (99869863 / 2500000000) (182137663 / 25000000)
      (1459000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point2163841 : PowerPoint 2163841 1458 (49583261 / 1250000000) := by
  exact
    power_point 1471 2 2163841 1458 11 21 (49583261 / 1250000000) (72936977 / 10000000)
      (1471000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- On row 0, collect the positive credits for powers above 1985281
through 2163841. Both endpoint lags are checked at every step. -/
theorem power_0_2163841 :
    PowerBlock midRow0 1985281 2163841 (178124959781369 / 25000000000000000000) := by
  have h := PowerBlock.start midRow0 1985281
  have h :=
    h.step
      (point2024929.credit mid_row_0_valid (by decide +kernel) (11459 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (467734802703 / 1250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2036329.credit mid_row_0_valid (by decide +kernel) (11459 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (467169415643 / 625000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2042041.credit mid_row_0_valid (by decide +kernel) (11459 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (14003796580403 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2048383.credit mid_row_0_valid (by decide +kernel) (6307 / 500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (36546418801291 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2053489.credit mid_row_0_valid (by decide +kernel) (6307 / 500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (49340914987021 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2070721.credit mid_row_0_valid (by decide +kernel) (78989 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (65307130435503 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2093809.credit mid_row_0_valid (by decide +kernel) (46787 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2629100395503 / 781250000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2097152.credit mid_row_0_valid (by decide +kernel) (46787 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4296137460319 / 1250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2105401.credit mid_row_0_valid (by decide +kernel) (1669 / 78125000) (by decide +kernel)
        (by decide +kernel))
      (by decide) (26839897212771 / 6250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2111209.credit mid_row_0_valid (by decide +kernel) (1669 / 78125000) (by decide +kernel)
        (by decide +kernel))
      (by decide) (32192742959907 / 6250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2128681.credit mid_row_0_valid (by decide +kernel) (237433 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (152483373021307 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point2163841.credit mid_row_0_valid (by decide +kernel) (258571 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (178124959781369 / 25000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 1, collect the positive credits for powers above 1985281
through 2163841. Both endpoint lags are checked at every step. -/
theorem power_1_2163841 : PowerBlock midRow1 1985281 2163841 (0) := by
  have h := PowerBlock.start midRow1 1985281
  exact h.extend (by decide)

/-- On row 2, collect the positive credits for powers above 1985281
through 2163841. Both endpoint lags are checked at every step. -/
theorem power_2_2163841 : PowerBlock midRow2 1985281 2163841 (0) := by
  have h := PowerBlock.start midRow2 1985281
  exact h.extend (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
