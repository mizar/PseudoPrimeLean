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

/-! # Power credits through 1985281 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1515361 : PowerPoint 1515361 1423 (462426131 / 10000000000) := by
  exact
    power_point 1231 2 1515361 1423 10 21 (462426131 / 10000000000) (71155821 / 10000000)
      (1231000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1530169 : PowerPoint 1530169 1424 (460497613 / 10000000000) := by
  exact
    power_point 1237 2 1530169 1424 10 21 (460497613 / 10000000000) (142408887 / 20000000)
      (1237000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1560001 : PowerPoint 1560001 1426 (57086457 / 1250000000) := by
  exact
    power_point 1249 2 1560001 1426 10 21 (57086457 / 1250000000) (713009849 / 100000000)
      (1249000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1585081 : PowerPoint 1585081 1427 (453570961 / 10000000000) := by
  exact
    power_point 1259 2 1585081 1427 10 21 (453570961 / 10000000000) (713807301 / 100000000)
      (1259000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1594323 : PowerPoint 1594323 1428 (13921187 / 2000000000) := by
  exact
    power_point 3 13 1594323 1428 2 21 (13921187 / 2000000000) (54930613 / 50000000)
      (1262665039 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1630729 : PowerPoint 1630729 1430 (224033479 / 5000000000) := by
  exact
    power_point 1277 2 1630729 1430 10 21 (224033479 / 5000000000) (715226883 / 100000000)
      (1277000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1635841 : PowerPoint 1635841 1430 (1747907 / 39062500) := by
  exact
    power_point 1279 2 1635841 1430 10 21 (1747907 / 39062500) (357691689 / 50000000)
      (1279000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1646089 : PowerPoint 1646089 1431 (2789149 / 62500000) := by
  exact
    power_point 1283 2 1646089 1431 10 21 (2789149 / 62500000) (357847817 / 50000000)
      (1283000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1661521 : PowerPoint 1661521 1432 (8889523 / 200000000) := by
  exact
    power_point 1289 2 1661521 1432 10 21 (8889523 / 200000000) (358081099 / 50000000)
      (1289000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1666681 : PowerPoint 1666681 1432 (443883647 / 10000000000) := by
  exact
    power_point 1291 2 1666681 1432 10 21 (443883647 / 10000000000) (716317237 / 100000000)
      (1291000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1682209 : PowerPoint 1682209 1433 (55264527 / 1250000000) := by
  exact
    power_point 1297 2 1682209 1433 10 21 (55264527 / 1250000000) (179195229 / 25000000)
      (1297000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem point1985281 : PowerPoint 1985281 1450 (205837771 / 5000000000) := by
  exact
    power_point 1409 2 1985281 1450 11 21 (205837771 / 5000000000) (725063549 / 100000000)
      (1409000001 / 1000000) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- On row 0, collect the positive credits for powers above 1510441
through 1985281. Both endpoint lags are checked at every step. -/
theorem power_0_1985281 :
    PowerBlock midRow0 1510441 1985281 (1555516035447 / 25000000000000000000) := by
  have h := PowerBlock.start midRow0 1510441
  have h :=
    h.step
      (point1985281.credit mid_row_0_valid (by decide +kernel) (7557 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1555516035447 / 25000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 1, collect the positive credits for powers above 1510441
through 1985281. Both endpoint lags are checked at every step. -/
theorem power_1_1985281 :
    PowerBlock midRow1 1510441 1985281 (28389272304053 / 20000000000000000000) := by
  have h := PowerBlock.start midRow1 1510441
  have h :=
    h.step
      (point1515361.credit mid_row_1_valid (by decide +kernel) (259461 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (119981546375391 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1530169.credit mid_row_1_valid (by decide +kernel) (23849 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (28389272304053 / 20000000000000000000) (by decide +kernel)
  exact h.extend (by decide)

/-- On row 2, collect the positive credits for powers above 1510441
through 1985281. Both endpoint lags are checked at every step. -/
theorem power_2_1985281 :
    PowerBlock midRow2 1510441 1985281 (444717526315321 / 6250000000000000000) := by
  have h := PowerBlock.start midRow2 1510441
  have h :=
    h.step
      (point1515361.credit mid_row_2_valid (by decide +kernel) (1934273 / 5000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (894458379687763 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1530169.credit mid_row_2_valid (by decide +kernel) (3347141 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (3330267200249959 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1560001.credit mid_row_2_valid (by decide +kernel) (2418457 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (4434756332544751 / 100000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1585081.credit mid_row_2_valid (by decide +kernel) (2008047 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2672774070033959 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1594323.credit mid_row_2_valid (by decide +kernel) (203941 / 1250000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (2729556085993299 / 50000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1630729.credit mid_row_2_valid (by decide +kernel) (974073 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1473890524491633 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1635841.credit mid_row_2_valid (by decide +kernel) (974073 / 10000000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1582856221465137 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1646089.credit mid_row_2_valid (by decide +kernel) (34507 / 500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1659852353099537 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1661521.credit mid_row_2_valid (by decide +kernel) (108527 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (1708090016230587 / 25000000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1666681.credit mid_row_2_valid (by decide +kernel) (108527 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (439065844197139 / 6250000000000000000) (by decide +kernel)
  have h :=
    h.step
      (point1682209.credit mid_row_2_valid (by decide +kernel) (51133 / 2500000000)
        (by decide +kernel) (by decide +kernel))
      (by decide) (444717526315321 / 6250000000000000000) (by decide +kernel)
  exact h.extend (by decide)

end PseudoPrime.PrimeTestBounds.MillerRabin
