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

/-! # Power credits through 3806401 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point3500641 : PowerPoint 3500641 1506 (64429531 / 2000000000) := by
  exact
    power_point 1871 2 3500641 1506 11 22 (64429531 / 2000000000) (75342283 / 10000000)
      (1871000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3508129 : PowerPoint 3508129 1507 (321849297 / 10000000000) := by
  exact
    power_point 1873 2 3508129 1507 11 22 (321849297 / 10000000000) (188382417 / 25000000)
      (1873000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3523129 : PowerPoint 3523129 1507 (160627171 / 5000000000) := by
  exact
    power_point 1877 2 3523129 1507 11 22 (160627171 / 5000000000) (753743001 / 100000000)
      (1877000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3530641 : PowerPoint 3530641 1507 (160478871 / 5000000000) := by
  exact
    power_point 1879 2 3530641 1507 11 22 (160478871 / 5000000000) (753849497 / 100000000)
      (1879000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3568321 : PowerPoint 3568321 1508 (79870861 / 2500000000) := by
  exact
    power_point 1889 2 3568321 1508 11 22 (79870861 / 2500000000) (188595071 / 25000000)
      (1889000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3613801 : PowerPoint 3613801 1510 (158866603 / 5000000000) := by
  exact
    power_point 1901 2 3613801 1510 11 22 (158866603 / 5000000000) (188753383 / 25000000)
      (1901000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3636649 : PowerPoint 3636649 1510 (158432859 / 5000000000) := by
  exact
    power_point 1907 2 3636649 1510 11 22 (158432859 / 5000000000) (377664329 / 50000000)
      (1907000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3659569 : PowerPoint 3659569 1511 (316003259 / 10000000000) := by
  exact
    power_point 1913 2 3659569 1511 11 22 (316003259 / 10000000000) (377821397 / 50000000)
      (1913000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3728761 : PowerPoint 3728761 1513 (313445603 / 10000000000) := by
  exact
    power_point 1931 2 3728761 1513 11 22 (313445603 / 10000000000) (378289663 / 50000000)
      (1931000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3736489 : PowerPoint 3736489 1513 (39145517 / 1250000000) := by
  exact
    power_point 1933 2 3736489 1513 11 22 (39145517 / 1250000000) (151336569 / 20000000)
      (1933000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3798601 : PowerPoint 3798601 1515 (310931623 / 10000000000) := by
  exact
    power_point 1949 2 3798601 1515 11 22 (310931623 / 10000000000) (757507167 / 100000000)
      (1949000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3806401 : PowerPoint 3806401 1515 (155327469 / 5000000000) := by
  exact
    power_point 1951 2 3806401 1515 11 22 (155327469 / 5000000000) (189402433 / 25000000)
      (1951000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- On row 0, collect the positive credits for powers above 3485689
through 3806401. Both endpoint lags are checked at every step. -/
theorem power_0_3806401 :
    PowerBlock midRow0 3485689 3806401 (3982397772773 / 100000000000000000000) := by
  have h := PowerBlock.start midRow0 3485689
  have h :=
    h.step
      (point3500641.credit mid_row_0_valid (by decide +kernel) (2089 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (134593290259 / 10000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3508129.credit mid_row_0_valid (by decide +kernel) (2407 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2120624160469 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3523129.credit mid_row_0_valid (by decide +kernel) (2407 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2893883361663 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3530641.credit mid_row_0_valid (by decide +kernel) (2407 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3666428646657 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3568321.credit mid_row_0_valid (by decide +kernel) (989 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3982397772773 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 1, collect the positive credits for powers above 3485689
through 3806401. Both endpoint lags are checked at every step. -/
theorem power_1_3806401 :
    PowerBlock midRow1 3485689 3806401 (108326530594209 / 100000000000000000000) := by
  have h := PowerBlock.start midRow1 3485689
  have h :=
    h.step
      (point3500641.credit mid_row_1_valid (by decide +kernel) (3171 / 625000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (204306042801 / 1250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3508129.credit mid_row_1_valid (by decide +kernel) (1097 / 250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (761680764411 / 2500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3523129.credit mid_row_1_valid (by decide +kernel) (1097 / 250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (222819355517 / 500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3530641.credit mid_row_1_valid (by decide +kernel) (1097 / 250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1466187420559 / 2500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3568321.credit mid_row_1_valid (by decide +kernel) (18791 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4415895225923 / 6250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3613801.credit mid_row_1_valid (by decide +kernel) (213 / 80000000) (by decide +kernel)
        (by decide +kernel))
      (by decide) (39556985112259 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3636649.credit mid_row_1_valid (by decide +kernel) (213 / 80000000) (by decide +kernel)
        (by decide +kernel))
      (by decide) (21887629991567 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3659569.credit mid_row_1_valid (by decide +kernel) (21941 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (94483947471987 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3728761.credit mid_row_1_valid (by decide +kernel) (14077 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (49448160612709 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3736489.credit mid_row_1_valid (by decide +kernel) (14077 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (10330473276789 / 10000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3798601.credit mid_row_1_valid (by decide +kernel) (8079 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (105816749350107 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3806401.credit mid_row_1_valid (by decide +kernel) (8079 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (108326530594209 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 2, collect the positive credits for powers above 3485689
through 3806401. Both endpoint lags are checked at every step. -/
theorem power_2_3806401 :
    PowerBlock midRow2 3485689 3806401 (421086226921337 / 100000000000000000000) := by
  have h := PowerBlock.start midRow2 3485689
  have h :=
    h.step
      (point3500641.credit mid_row_2_valid (by decide +kernel) (38991 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2512171843221 / 5000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3508129.credit mid_row_2_valid (by decide +kernel) (143787 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (96521181732159 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3523129.credit mid_row_2_valid (by decide +kernel) (143787 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (142713379805313 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3530641.credit mid_row_2_valid (by decide +kernel) (143787 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (188862930654267 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3568321.credit mid_row_2_valid (by decide +kernel) (26397 / 2000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (231029953010607 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3613801.credit mid_row_2_valid (by decide +kernel) (109673 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (53175341382449 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3636649.credit mid_row_2_valid (by decide +kernel) (109673 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (300628320802459 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3659569.credit mid_row_2_valid (by decide +kernel) (99233 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (165993136101403 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3728761.credit mid_row_2_valid (by decide +kernel) (79913 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (71406930135069 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3736489.credit mid_row_2_valid (by decide +kernel) (79913 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (382060536275513 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3798601.credit mid_row_2_valid (by decide +kernel) (981 / 156250000) (by decide +kernel)
        (by decide +kernel))
      (by decide) (80316413458789 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3806401.credit mid_row_2_valid (by decide +kernel) (981 / 156250000) (by decide +kernel)
        (by decide +kernel))
      (by decide) (421086226921337 / 100000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
