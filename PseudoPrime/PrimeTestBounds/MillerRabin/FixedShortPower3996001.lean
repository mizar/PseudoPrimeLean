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

/-! # Power credits through 3996001 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point3869893 : PowerPoint 3869893 1516 (25702697 / 1250000000) := by
  exact
    power_point 157 3 3869893 1516 7 22 (25702697 / 1250000000) (252812289 / 50000000)
      (983602181 / 500000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3892729 : PowerPoint 3892729 1517 (61529127 / 2000000000) := by
  exact
    power_point 1973 2 3892729 1517 11 22 (61529127 / 2000000000) (94841381 / 12500000)
      (1973000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3916441 : PowerPoint 3916441 1518 (6136713 / 200000000) := by
  exact
    power_point 1979 2 3916441 1518 11 22 (6136713 / 200000000) (189758673 / 25000000)
      (1979000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3948169 : PowerPoint 3948169 1518 (152881353 / 5000000000) := by
  exact
    power_point 1987 2 3948169 1518 11 22 (152881353 / 5000000000) (379719061 / 50000000)
      (1987000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3972049 : PowerPoint 3972049 1519 (304963223 / 10000000000) := by
  exact
    power_point 1993 2 3972049 1519 11 22 (304963223 / 10000000000) (75973963 / 10000000)
      (1993000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3988009 : PowerPoint 3988009 1519 (304432701 / 10000000000) := by
  exact
    power_point 1997 2 3988009 1519 11 22 (304432701 / 10000000000) (759940131 / 100000000)
      (1997000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point3996001 : PowerPoint 3996001 1520 (19010511 / 625000000) := by
  exact
    power_point 1999 2 3996001 1520 11 22 (19010511 / 625000000) (760040231 / 100000000)
      (1999000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- On row 0, collect the positive credits for powers above 3806401
through 3996001. Both endpoint lags are checked at every step. -/
theorem power_0_3996001 :
    PowerBlock midRow0 3806401 3996001 (59628882681 / 25000000000000000000) := by
  have h := PowerBlock.start midRow0 3806401
  have h :=
    h.step
      (point3972049.credit mid_row_0_valid (by decide +kernel) (9 / 2000000000) (by decide +kernel)
        (by decide +kernel))
      (by decide) (2744669007 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3988009.credit mid_row_0_valid (by decide +kernel) (9 / 2000000000) (by decide +kernel)
        (by decide +kernel))
      (by decide) (1371140829 / 5000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3996001.credit mid_row_0_valid (by decide +kernel) (347 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (59628882681 / 25000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 1, collect the positive credits for powers above 3806401
through 3996001. Both endpoint lags are checked at every step. -/
theorem power_1_3996001 :
    PowerBlock midRow1 3806401 3996001 (1045490530781 / 25000000000000000000) := by
  have h := PowerBlock.start midRow1 3806401
  have h :=
    h.step
      (point3869893.credit mid_row_1_valid (by decide +kernel) (143 / 250000000) (by decide +kernel)
        (by decide +kernel))
      (by decide) (3675485671 / 312500000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3892729.credit mid_row_1_valid (by decide +kernel) (469 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (58261045931 / 2500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3916441.credit mid_row_1_valid (by decide +kernel) (537 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4671132521 / 156250000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3948169.credit mid_row_1_valid (by decide +kernel) (537 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (455787888241 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3972049.credit mid_row_1_valid (by decide +kernel) (879 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (782873155789 / 20000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3988009.credit mid_row_1_valid (by decide +kernel) (879 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1045490530781 / 25000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 2, collect the positive credits for powers above 3806401
through 3996001. Both endpoint lags are checked at every step. -/
theorem power_2_3996001 :
    PowerBlock midRow2 3806401 3996001 (40957415294607 / 50000000000000000000) := by
  have h := PowerBlock.start midRow2 3806401
  have h :=
    h.step
      (point3869893.credit mid_row_2_valid (by decide +kernel) (55063 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1415267604911 / 12500000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3892729.credit mid_row_2_valid (by decide +kernel) (23953 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (13030106314799 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3916441.credit mid_row_2_valid (by decide +kernel) (41311 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (9683975041687 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3948169.credit mid_row_2_valid (by decide +kernel) (41311 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (25683631657157 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3972049.credit mid_row_2_valid (by decide +kernel) (35269 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (62123011226301 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3988009.credit mid_row_2_valid (by decide +kernel) (35269 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (7286004815787 / 10000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point3996001.credit mid_row_2_valid (by decide +kernel) (29769 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (40957415294607 / 50000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
